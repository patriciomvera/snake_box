import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s26149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963859940119330832) (lf 90117) (lf 90117)) (node (lf 10920724715757726105608) (lf 837755298235498524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 133605361377491) (lf 115455096930340) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283625) (lf 747678904822841364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1812045835) (lf 864790095440904244) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025301) (lf 136347495596072) (lf 134702591025301) (lf 134702591025301)) (node (lf 990912328639266970) (lf 127556906377290) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067569) (lf 101158828195876) (lf 8658067569) (lf 8658067569))) (node (node (lf 83418980840614172431630340) (lf 783705503087001616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004372998078618) (lf 1135007169977679926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 1044926382142177288) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 9003001991155533185062) (lf 3162411) (lf 3162411))) (node (node (lf 270351) (lf 819754091852234776) (lf 270351) (lf 270351)) (node (lf 4765294601) (lf 74773166129160) (lf 4765294601) (lf 4765294601)) (node (lf 17248952553) (lf 81369766199308) (lf 17248952553) (lf 17248952553)) (node (lf 3490139) (lf 1099005864776204344) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 5637693464) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1116978477548601372) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 945860936248999974) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 801722103438393364) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 927847087293972544) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 864786791604420654) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 134148203995224) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 101162317971492) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 7084360451406527102992) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671697354908) (lf 9298086860234290741312) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 136905372803301) (lf 801715507710803976) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 1044936280565547058) (lf 3473723) (lf 3473723))) (node (node (lf 1564823) (lf 918839882200645656) (lf 1564823) (lf 1564823)) (node (lf 8043708269824413548682) (lf 74774039224328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 1098976173398310924) (lf 16577880243) (lf 16577880243)) (node (lf 3375473) (lf 9002956971651933814852) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 918823944650850332) (lf 10000343173) (lf 10000343173)) (node (lf 63225878437907) (lf 864791188308672552) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 12818677802) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025498824900700) (lf 8117450179329202356244) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1224988445433233416) (lf 1117005968225271886) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136297) (lf 9150422829054728552500) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 909801896485683208) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 1098993765584617508) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107210760) (lf 918813494458548240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581217) (lf 9298086866831360507980) (lf 1581217) (lf 1581217)) (node (lf 68727060930661) (lf 882780301003620360) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 990889780731117618) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 117653516222488) (lf 319523) (lf 319523)) (node (lf 13758980293) (lf 6376062988) (lf 13758980293) (lf 13758980293)) (node (lf 139104933028069) (lf 909835981346619404) (lf 139104933028069) (lf 139104933028069)) (node (lf 3449251) (lf 1044956073117319238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 117658683621416) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 1116998268757737512) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901657) (lf 107758515585092) (lf 8120901657) (lf 8120901657)) (node (lf 974943) (lf 990873288056700948) (lf 974943) (lf 974943))) (node (node (lf 12013723795) (lf 819734300642705424) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 1116991671688134708) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 1044916486537379848) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 828753596807315494) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 95660598951960) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358017388738) (lf 981897974504915022) (lf 125358017388738) (lf 125358017388738)) (node (lf 16175194287) (lf 127552476348424) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 909828285704781880) (lf 3162451) (lf 3162451))) (node (node (lf 56628540203047) (lf 1080949679992406044) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071970524325265550) (lf 105013293285396) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880279) (lf 1098999263142838284) (lf 16577880279) (lf 16577880279)) (node (lf 98966985793588) (lf 127557442568274) (lf 98966985793588) (lf 98966985793588))))) (node (node (node (node (lf 548871) (lf 1134996725959720976) (lf 548871) (lf 548871)) (node (lf 32438747488267) (lf 9150449837458353291292) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 15570821156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315284712) (lf 747678907909849108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5033517067) (lf 963869287243235380) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 1117012562409111592) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294605) (lf 115461539430482) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 882803388063301668) (lf 8657969217) (lf 8657969217))) (node (node (lf 810733704834072708) (lf 918813493921382416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550840477) (lf 1080966172667183162) (lf 12550840477) (lf 12550840477)) (node (lf 6912794663) (lf 882780298319052808) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 828760191729549354) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 98961684070424) (lf 188431) (lf 188431)) (node (lf 180324605132808) (lf 105012487602184) (lf 180324605132808) (lf 180324605132808)) (node (lf 1990771) (lf 1098959680723648524) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 1044943978355015748) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7158066364012550996100) (lf 131952334995480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974447) (lf 918829986595848232) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 105014501408806) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315707) (lf 7231952420594004721684) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 981890282822516800) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 927837186387722286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733389981) (lf 15570821228) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408135) (lf 107758045659172) (lf 3408135) (lf 3408135))) (node (node (lf 963870385950048390) (lf 7896017190651223769104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 1116998268757901376) (lf 516151) (lf 516151)) (node (lf 136355080093924) (lf 7453313342881852227592) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375425) (lf 7453367409167124955186) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 1116998268757737496) (lf 2214830105) (lf 2214830105)) (node (lf 1679437) (lf 81370235961356) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 990893079265738764) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 1098986069003272260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 95668450738216) (lf 2617319431) (lf 2617319431)) (node (lf 102816619602099) (lf 1116992771199516712) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211594469526) (lf 97862910935090) (lf 118211594469526) (lf 118211594469526)) (node (lf 17249050869) (lf 1044943975133790228) (lf 17249050869) (lf 17249050869))) (node (node (lf 1187983) (lf 136350381572180) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 7896071253637961613364) (lf 66524816023605) (lf 66524816023605)) (node (lf 942147) (lf 74774038544392) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 1098999263142838308) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 1080943082922999824) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1117004865827668044) (lf 565315) (lf 565315)) (node (lf 13429788193594314408012) (lf 891787500258377736) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424585) (lf 1099005864373551154) (lf 3424585) (lf 3424585))) (node (node (lf 1466531) (lf 138546787287064) (lf 1466531) (lf 1466531)) (node (lf 120960038027460) (lf 7248535564) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863540) (lf 127556905418764) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3219847) (lf 127556905533514) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924423) (lf 138546787147816) (lf 1140924423) (lf 1140924423)) (node (lf 64325255864341) (lf 963882476215304232) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961290) (lf 107764958199876) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105591) (lf 1044956069761875988) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 927820693310210064) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780468) (lf 9150666023434607001652) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8929278100447367282850) (lf 74769609555976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7453367402570055188518) (lf 3178789) (lf 3178789))) (node (node (lf 10478164982626875818004) (lf 105557411561496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026932878448541828) (lf 1117010363385823316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911023) (lf 990866692060708872) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 945857082723811384) (lf 3293523) (lf 3293523))) (node (node (lf 88859811120685952352403462) (lf 7527055294175667142684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695889) (lf 127553281712148) (lf 1695889) (lf 1695889)) (node (lf 16577650871) (lf 747678904554389524) (lf 16577650871) (lf 16577650871)) (node (lf 131952334995523) (lf 1098999263142838360) (lf 131952334995523) (lf 131952334995523))))) (node (node (node (node (lf 1106053) (lf 98966985670680) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 105014500868134) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315186360) (lf 801722100888190996) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15944059559941) (lf 837769597188259894) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 1135043453861691432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 127557442461778) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105593) (lf 97863783039012) (lf 2105593) (lf 2105593))) (node (node (lf 810733704834072708) (lf 1080943082922639376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581237) (lf 8043699256020504772672) (lf 1581237) (lf 1581237)) (node (lf 15638257831) (lf 6789203534629336137736) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 101160975794218) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 864791188308672536) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 891787499385962504) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896979) (lf 15569551372) (lf 7986896979) (lf 7986896979)) (node (lf 3162467) (lf 909834882774548548) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 85764591607836) (lf 2483101701) (lf 2483101701)) (node (lf 1974465) (lf 837768490630152232) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 105015708942378) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 828743701202665492) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 112161125466188) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 1116988373153251374) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 134153237332076) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 1098986069003108388) (lf 3293453) (lf 3293453))) (node (node (lf 31337759285257) (lf 7084369458605781860368) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 8855419045659984740416) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 1044936277746974728) (lf 8255283307) (lf 8255283307)) (node (lf 3506497) (lf 9002893911361545863218) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 981896874993221656) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 105015306240012) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528306044981) (lf 891820483057057804) (lf 66528306044981) (lf 66528306044981)) (node (lf 3228021) (lf 127556503044164) (lf 3228021) (lf 3228021)))) (node (node (node (lf 79187223900077411688054791) (lf 102265520603176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8929043885775664726162) (lf 102260219002920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 882806688410271800) (lf 5973401685) (lf 5973401685)) (node (lf 1056891) (lf 1044946174157078548) (lf 1056891) (lf 1056891))) (node (node (lf 1812111379) (lf 1080983768276009050) (lf 1812111379) (lf 1812111379)) (node (lf 35737953443865) (lf 9298023803242437673012) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 6567707497755597504520) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 801731996492840998) (lf 3490073) (lf 3490073))) (node (node (lf 12550643867) (lf 783712100156669976) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 9298122895628379537484) (lf 1614019) (lf 1614019)) (node (lf 7584211047) (lf 1044946173351772168) (lf 7584211047) (lf 7584211047)) (node (lf 3260747) (lf 7748515317645549535288) (lf 3260747) (lf 3260747))) (node (node (lf 10773348921001831055364) (lf 783712100156768284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 81370236092436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 990907372917112844) (lf 2023543) (lf 2023543)) (node (lf 3473789) (lf 127556905697354) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2751602697) (lf 864786796906020910) (lf 2751602697) (lf 2751602697)) (node (lf 11363716797751741415444) (lf 1135019264605519912) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510733439179) (lf 909835982755938374) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 1098959680724369428) (lf 2056431) (lf 2056431))) (node (node (lf 46731190509587) (lf 1080943082922508304) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 7527136373262611120182) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 891787497707962376) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 891803991590617126) (lf 3309861) (lf 3309861))) (node (node (lf 10537361557) (lf 117653515862040) (lf 10537361557) (lf 10537361557)) (node (lf 56630687883271) (lf 1135039055815114836) (lf 56630687883271) (lf 56630687883271)) (node (lf 1657395039200723052) (lf 1098953083654602760) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408215) (lf 990893079266000952) (lf 3408215) (lf 3408215))) (node (node (lf 1035927981531652258) (lf 810733700471226396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131955221430416) (lf 6375686180) (lf 131955221430416) (lf 131955221430416)) (node (lf 13872528070710259515448) (lf 882786895388770324) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 783715955024183312) (lf 127558113656924) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1597573) (lf 112161125400600) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 9298077833243826683932) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995625029) (lf 882796792805621798) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 6789203541226405904404) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474035109892) (lf 1135007172595253302) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669491) (lf 9150395804158429397038) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 15570034776) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162371) (lf 909828284765110308) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 7527055287578597376016) (lf 5838675991) (lf 5838675991)) (node (lf 16980123805) (lf 927847081992372288) (lf 16980123805) (lf 16980123805)) (node (lf 16577781927) (lf 7748434226463977652232) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 990902974870536234) (lf 3277113) (lf 3277113))) (node (node (lf 1269911) (lf 1080963973643681816) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 74773166751752) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 127554489204748) (lf 16846332147) (lf 16846332147)) (node (lf 3244397) (lf 9002920942854914785348) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630618117) (lf 810737553593761820) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 98961684070440) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 12818513962) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 114852675792889672658419804) (lf 9002839851673342902292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187857) (lf 113260637093966) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 819754093865517108) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810593) (lf 747672307484426248) (lf 1810593) (lf 1810593)) (node (lf 3440913) (lf 127556905418788) (lf 3440913) (lf 3440913))) (node (node (lf 84626873552489231146975240) (lf 8855301925681393827856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1441222253865320504) (lf 927853679062138956) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943819) (lf 7748515291257270468616) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1044946176170344498) (lf 3227973) (lf 3227973))) (node (node (lf 1319057) (lf 113255335444504) (lf 1319057) (lf 1319057)) (node (lf 51132458639373) (lf 108858027065356) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676557187077582389300) (lf 990899676335603724) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3252619) (lf 1044950575559098438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 112161125400616) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 105558753935400) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882073) (lf 891820484734795844) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 702640708586242064) (lf 3422773267) (lf 3422773267)) (node (lf 94298575369917379513745432) (lf 8855364995867386429492) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1990887) (lf 7453151213295266594824) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 6789203551122010554406) (lf 3440925) (lf 3440925))) (node (node (lf 14698373275) (lf 85767544340504) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 8117513223126915891208) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 882806689282687032) (lf 3408207) (lf 3408207))) (node (node (lf 30239724216359) (lf 918820090991149084) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197967) (lf 882786897200971796) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 7248478220) (lf 16712130803) (lf 16712130803)) (node (lf 3383707) (lf 127557442404434) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79174032212100) (lf 1080959579020197934) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443154611) (lf 1117005965339246632) (lf 16443154611) (lf 16443154611)) (node (lf 121510733373595) (lf 108858899685446) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 127554489204772) (lf 1958079) (lf 1958079))) (node (node (lf 46732801155093) (lf 6641530507245635469328) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 9298023804341949300790) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443580645) (lf 990866690986508296) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 9002956955159259398182) (lf 3326247) (lf 3326247))) (node (node (lf 14832345237) (lf 810743593928343576) (lf 14832345237) (lf 14832345237)) (node (lf 1035941177349128326) (lf 105014501302310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202318730371180) (lf 828743699054886924) (lf 202318730371180) (lf 202318730371180)) (node (lf 3277145) (lf 1044956072177795128) (lf 3277145) (lf 3277145))) (node (node (lf 31338833174565) (lf 7084369465202851627036) (lf 31338833174565) (lf 31338833174565)) (node (lf 102157552558725185994768402) (lf 107758515421220) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710125068344) (lf 990873288056274964) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 864780748316999696))))) (node (node (node (node (node (lf 155653) (lf 981874338628845584) (lf 155653) (lf 155653)) (node (lf 1333088032240467976) (lf 7527136358968959959068) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410953375891) (lf 12818513956) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283577) (lf 6567788569145960087572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2885787659) (lf 918833290969448500) (lf 2885787659) (lf 2885787659)) (node (lf 16443154581) (lf 138546787287080) (lf 16443154581) (lf 16443154581)) (node (lf 1126020867820241050) (lf 127556905590858) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067521) (lf 15569600548) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980840616371454885892) (lf 810727101253877776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581243) (lf 7527136375461634375738) (lf 1581243) (lf 1581243)) (node (lf 7449927719) (lf 747672312182259720) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 127554489778214) (lf 3309867) (lf 3309867))) (node (node (lf 778273) (lf 864790088797028376) (lf 778273) (lf 778273)) (node (lf 5973270537) (lf 860268901815189512) (lf 5973270537) (lf 5973270537)) (node (lf 17248952553) (lf 990873288056143884) (lf 17248952553) (lf 17248952553)) (node (lf 3539291) (lf 1098979471933669432) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 13086916632) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 1134992876326518812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 105014501244966) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 1044932980017348628) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 105564055699520) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 7600977388355065577518) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 127558114336860) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 1098979471933243428) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 7527082309176361648144) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 963875879145603136) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465828) (lf 9002812823478508863496) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 828760195219259442) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 105558753935384) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 1098983321566609416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 882806686598234124) (lf 16846315731) (lf 16846315731)) (node (lf 3408241) (lf 990899676335767620) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221568645) (lf 927831143905607708) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319406406334308386) (lf 918834384642424872) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164807) (lf 882810542271004722) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 1044942875622146068) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1224996691971784716) (lf 1135020366734786638) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 7527136372163099492404) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 74772696367112) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 15569977380) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107194376) (lf 8043699229632225706000) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105537) (lf 963882476215369804) (lf 2105537) (lf 2105537)) (node (lf 68727060930637) (lf 9002893888271801679880) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 1098976173398622258) (lf 3293511) (lf 3293511))) (node (node (lf 352291) (lf 119852807913496) (lf 352291) (lf 352291)) (node (lf 14832738507) (lf 120952655151116) (lf 14832738507) (lf 14832738507)) (node (lf 139104933028021) (lf 127556636950540) (lf 139104933028021) (lf 139104933028021)) (node (lf 3506553) (lf 127556637261894) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13356032135) (lf 131952334995496) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 1135012667535654952) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900403601495457816) (lf 990899676537126980) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 909407) (lf 127553281654804) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 837748699420622864) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 1135006070466052148) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 666607518889443336) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 1044936279760240678) (lf 3408159) (lf 3408159))) (node (node (lf 51129237020685) (lf 98959536488472) (lf 51129237020685) (lf 51129237020685)) (node (lf 112163408068740) (lf 1080977167783460942) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040943823) (lf 74774039166984) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 1044946176572997688) (lf 3195219) (lf 3195219))) (node (node (lf 56628003266567) (lf 1116978477548240924) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695949) (lf 81370236518420) (lf 1695949) (lf 1695949)) (node (lf 16577880247) (lf 15570141196) (lf 16577880247) (lf 16577880247)) (node (lf 100066497421366) (lf 1099005866521034834) (lf 100066497421366) (lf 100066497421366))))) (node (node (node (node (lf 155659) (lf 89620666875928) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 9298023790048298139676) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 15570034724) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854497302812360888) (lf 1044926382947483668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13624270987) (lf 981883685752750132) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 1135026961187029032) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 115455096979538) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050873) (lf 891810587452260388) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 927820693310341136) (lf 85771907383428) (lf 85771907383428)) (node (lf 1532061) (lf 7600977398250670227520) (lf 1532061) (lf 1532061)) (node (lf 16040927463) (lf 74772696612872) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 127555294609450) (lf 3506479) (lf 3506479))) (node (node (lf 778263) (lf 1080962874132037656) (lf 778263) (lf 778263)) (node (lf 180325813108744) (lf 860285394489851912) (lf 180325813108744) (lf 180325813108744)) (node (lf 7986913395) (lf 91262015537164) (lf 7986913395) (lf 7986913395)) (node (lf 3342685) (lf 891820485607211076) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1089541) (lf 136350381572120) (lf 1089541) (lf 1089541)) (node (lf 12953444497) (lf 95663149137960) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610181) (lf 1098983323579875366) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846250203) (lf 7305739396888977145876) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 1080969474624847936) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 963865983540953134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 15570141279) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 990899676335603748) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 8855247882485865283600) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 1135012667535818816) (lf 516143) (lf 516143)) (node (lf 136355549880550) (lf 7748461248061741924360) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408193) (lf 882803389405626418) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 1135012667535654936) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 12818087948) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867109) (lf 127555697311756) (lf 68727597867109) (lf 68727597867109)) (node (lf 3506545) (lf 1044956072983101508) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4764803079) (lf 98966985670696) (lf 4764803079) (lf 4764803079)) (node (lf 100617462112403) (lf 1135007169977434152) (lf 100617462112403) (lf 100617462112403)) (node (lf 135254360342678) (lf 990889780932476978) (lf 135254360342678) (lf 135254360342678)) (node (lf 17249050845) (lf 9002902902068126203924) (lf 17249050845) (lf 17249050845))) (node (node (lf 1187977) (lf 136352529055828) (lf 1187977) (lf 1187977)) (node (lf 31339638497305) (lf 8043645206227906461748) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 1098953083653816328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 15570141220) (lf 3408153) (lf 3408153))) (node (node (lf 6107389979) (lf 1134986279256752144) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 1135019264605585484) (lf 581699) (lf 581699)) (node (lf 13429788191944845590604) (lf 9002902895471056437256) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3457353) (lf 1098976173398786098) (lf 3457353) (lf 3457353))) (node (node (lf 29139809902597) (lf 1117010363385823256) (lf 29139809902597) (lf 29139809902597)) (node (lf 1695823) (lf 134153237331980) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498612) (lf 111057922768908) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3375485) (lf 111057922883658) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541666164743) (lf 810743601377476654) (lf 22541666164743) (lf 22541666164743)) (node (lf 64324987297813) (lf 981896874993221672) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 107759388057668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 9003001981259928535060) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 79170474541072) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 9298239976024551850036) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 801715503818375176) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 882796792335859750) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875817996) (lf 112155286634520) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 1080983764853276756) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 9003001974662858768392) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 8117513249515194957880) (lf 3342675) (lf 3342675))) (node (node (lf 100617059360903) (lf 783712102706954268) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974477) (lf 105013293449236) (lf 1974477) (lf 1974477)) (node (lf 2039929) (lf 81366679322644) (lf 2039929) (lf 2039929)) (node (lf 89619861536784) (lf 15570141272) (lf 89619861536784) (lf 89619861536784))))) (node (node (node (node (lf 1138821) (lf 100066497314840) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 8043699236229295472668) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369477) (lf 860285396503117862) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410180968632) (lf 828743699055067156) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 42333143965709) (lf 864791194952532022) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 6715425586424339398702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 120959097602136) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 1098976173398310948) (lf 17249018049) (lf 17249018049))) (node (node (lf 98966516703364) (lf 1116971880478474256) (lf 98966516703364) (lf 98966516703364)) (node (lf 16980123829) (lf 8855355995265201438784) (lf 16980123829) (lf 16980123829)) (node (lf 16040911047) (lf 7231925392399170682888) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 990893079265738794) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 918834384642424856) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 909801897895477256) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986896947) (lf 134148203511820) (lf 7986896947) (lf 7986896947)) (node (lf 3309923) (lf 8117477227315245695044) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630585349) (lf 89620666974236) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 864790088797028392) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 107764957872170) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 8117396136133673811988) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 963882481382768716) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813353) (lf 1135002771931168814) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 134148204101727) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 108857557303332) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 7527091316375616405520) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 9150666030031676768320) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 828737105475076104) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 891810588660383794) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 1080976068271767576) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 105015708942348) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528305913909) (lf 909834881834975244) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277173) (lf 1099005865581510724) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9597689991) (lf 105564055535656) (lf 9597689991) (lf 9597689991)) (node (lf 8929061900174174208146) (lf 1080966172666970152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603545) (lf 105015709204536) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056887) (lf 909808495837659156) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 1135026963804553306) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 918833285667848244) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 828753594659717158) (lf 3522841) (lf 3522841))) (node (node (lf 14698127515) (lf 810733698323546136) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 8855419052257054507084) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 909801898767892488) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 882806687940509752) (lf 3342667) (lf 3342667))) (node (node (lf 88255274414891845003001860) (lf 810733698323644444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920488879339913230) (lf 860278798225293332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 127557442355212) (lf 8121147479) (lf 8121147479)) (node (lf 3506557) (lf 1099005865984163914) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2751668233) (lf 918829992434565166) (lf 2751668233) (lf 2751668233)) (node (lf 12416622771) (lf 113255335444520) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139091) (lf 945864779774967878) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 91262283989028) (lf 2056383) (lf 2056383))) (node (node (lf 29139004497941) (lf 1116971880478343184) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 864791189650931766) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 909801896485879816) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 7748542329347709157414) (lf 3326245) (lf 3326245))) (node (node (lf 14832345243) (lf 131948911853592) (lf 14832345243) (lf 14832345243)) (node (lf 98531217821735768159698950) (lf 9150666042126304673878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713644) (lf 81366276538380) (lf 202317723713644) (lf 202317723713644)) (node (lf 3424599) (lf 127555697573944) (lf 3424599) (lf 3424599))) (node (node (lf 1035923583015338118) (lf 8855247889082935050268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 105015306240036) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 891794094777729044) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 810737552788455440) (lf 1099005867192123484) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1138823) (lf 112163272884248) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 927827290783072284) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045651) (lf 891817740720455718) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 864793393975787578) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 9297969756748374245422) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718491165) (lf 12818677848) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 101160975794212) (lf 3187075) (lf 3187075))) (node (node (lf 5838659591) (lf 783705505637187600) (lf 5838659591) (lf 5838659591)) (node (lf 1482909) (lf 8043708263219759530048) (lf 1482909) (lf 1482909)) (node (lf 15503777959) (lf 801715506368626696) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 134155988795434) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 1116992771199516696) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 127556167729160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1098969576328445964) (lf 16443662547) (lf 16443662547)) (node (lf 3260781) (lf 945863679793578052) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2483200005) (lf 819744752848519196) (lf 2483200005) (lf 2483200005)) (node (lf 32439150206995) (lf 1080962874132037672) (lf 32439150206995) (lf 32439150206995)) (node (lf 1761367) (lf 120952655151146) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619420) (lf 7453367392674450538516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9346855575561) (lf 963883580894396494) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 9150404814656219037748) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248788641) (lf 801715503818178568) (lf 17248788641) (lf 17248788641)) (node (lf 3457297) (lf 115454627168292) (lf 3457297) (lf 3457297))) (node (node (lf 84628054144109948558278664) (lf 9150449830861283524624) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 7896134317226884448332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 882780299661443080) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 9002920932959310135346) (lf 3260741) (lf 3260741))) (node (node (lf 1581217) (lf 963883575726948376) (lf 1581217) (lf 1581217)) (node (lf 59928551661581) (lf 111057050353676) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434528969722038816768052) (lf 127556502716428) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3375481) (lf 127556637098054) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208351879) (lf 112155286855720) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 963875879145439272) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901717) (lf 909834883244310596) (lf 8120901717) (lf 8120901717)) (node (lf 1007727) (lf 1044950572203655188) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 79167521751056) (lf 5570453523) (lf 5570453523)) (node (lf 94300641436780481776877608) (lf 9150512901047276126260) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1892547) (lf 7748299118475156291592) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 801732000385220646) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 963856087935844376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5704884293) (lf 9298239989218691383372) (lf 5704884293) (lf 5704884293)) (node (lf 16175194347) (lf 1044950571398348808) (lf 16175194347) (lf 16175194347)) (node (lf 3440975) (lf 9002893914660080746552) (lf 3440975) (lf 3440975))) (node (node (lf 25841275035655) (lf 927827290380107804) (lf 25841275035655) (lf 25841275035655)) (node (lf 16040714439) (lf 891794096455729172) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 134148203937804) (lf 16712130791) (lf 16712130791)) (node (lf 3506559) (lf 115455969394770) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9664798854) (lf 1135002774548742190) (lf 9664798854) (lf 9664798854)) (node (lf 134702322573461) (lf 117653516222504) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139035) (lf 945866978798223434) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058960071049406) (lf 91266713174052) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 29139004465157) (lf 7084252365015470014480) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824091) (lf 918834385179476022) (lf 12550824091) (lf 12550824091)) (node (lf 15638241477) (lf 127552475922440) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 127554489614374) (lf 3424553) (lf 3424553))) (node (node (lf 990879889489084564) (lf 918829986595848216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575395639430) (lf 107764958093380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194345) (lf 882786895388639244) (lf 16175194345) (lf 16175194345)) (node (lf 3359067) (lf 990893080339775544) (lf 3359067) (lf 3359067))) (node (node (lf 22542605918217) (lf 7527091322972686172188) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 111063492804644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554793) (lf 127553281228820) (lf 136905775554793) (lf 136905775554793)) (lf 918823943845543952))))) (node (node (node (node (node (lf 548869) (lf 1080953530431176720) (lf 548869) (lf 548869)) (node (lf 1333096278779019272) (lf 864776895999770652) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 133605361344659) (lf 6376063012) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641238713) (lf 6789149498030877360148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5033271307) (lf 927840490224205876) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 1080981565829988392) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820175514) (lf 111057922941002) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658034801) (lf 134148203560996) (lf 8658034801) (lf 8658034801))) (node (node (lf 99516339626131) (lf 837748699420753936) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980123835) (lf 864793388674187322) (lf 16980123835) (lf 16980123835)) (node (lf 7986798663) (lf 9002758780282980319240) (lf 7986798663) (lf 7986798663)) (node (lf 3326251) (lf 1099005863568244774) (lf 3326251) (lf 3326251))) (node (node (lf 221207) (lf 918833285130780696) (lf 221207) (lf 221207)) (node (lf 5973254153) (lf 105012487553032) (lf 5973254153) (lf 5973254153)) (node (lf 1974505) (lf 127553281097740) (lf 1974505) (lf 1974505)) (node (lf 3178845) (lf 7453376426261984362564) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335435) (lf 117658683621400) (lf 1335435) (lf 1335435)) (node (lf 1581231) (lf 9150548916650155622428) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 990896932522786854) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980598971) (lf 801722104780570644) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239499) (lf 105558753960000) (lf 3154239499) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 918829987132964910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 127558113550428) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 891820483057057828) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 7600869285471334072336) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 981890277923520576) (lf 532543) (lf 532543)) (node (lf 1117024664621465828) (lf 7231952413996934955016) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522875) (lf 9002839868166017318962) (lf 3522875) (lf 3522875))) (node (node (lf 855771900466610318) (lf 963875879145439256) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8634058123378647646346) (lf 1098953083654496264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 909828284765110284) (lf 16846315699) (lf 16846315699)) (node (lf 3441009) (lf 127556502880324) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221666949) (lf 1080953531236483100) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 100061195714600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 882803389875388466) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599029) (lf 882786898073387028) (lf 16980599029) (lf 16980599029))) (node (node (lf 1224996691971784712) (lf 117658683621460) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542185) (lf 7600923348458071916596) (lf 35737953542185) (lf 35737953542185)) (node (lf 843843) (lf 990866690986311688) (lf 843843) (lf 843843)) (node (lf 3293461) (lf 134148203937828) (lf 3293461) (lf 3293461))) (node (node (lf 1946378259) (lf 9298077826646756917264) (lf 1946378259) (lf 1946378259)) (node (lf 12953526433) (lf 981896874993287244) (lf 12953526433) (lf 12953526433)) (node (lf 13429788193594314408036) (lf 7748524298456525225992) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 1044956071775141938) (lf 3342663) (lf 3342663))) (node (node (lf 417827) (lf 131948912214040) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 15570821132) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135043461982863588) (lf 111056580591628) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539321) (lf 1099005865715728454) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 136350381572136) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 927853678659469352) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 127556503724100) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 81371108933652) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 864770297587499024) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 9150548929844295155764) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990851) (lf 9002677715489687502856) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 828753598149492774) (lf 3473695) (lf 3473695))) (node (node (lf 10477894764999764770828) (lf 100059182333976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026932878448541828) (lf 8855419053356566134862) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943791) (lf 1098953083654438920) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 909828287046959160) (lf 3227987) (lf 3227987))) (node (node (lf 88858040197222780681601030) (lf 1134992876326158364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174932173) (lf 990873288258060308) (lf 16174932173) (lf 16174932173)) (node (lf 16577781975) (lf 134155988795404) (lf 16577781975) (lf 16577781975)) (node (lf 105564055560256) (lf 1098993765584830546) (lf 105564055560256) (lf 105564055560256))))) (node (node (node (node (lf 548883) (lf 10939072536) (lf 548883) (lf 548883)) (node (lf 10994736874783047434250) (lf 7600977378459460927516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 12818677796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284664) (lf 747678909252026388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624369291) (lf 1080962877555081268) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 1117024657037197352) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 990907373118521426) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105597) (lf 97862440861732) (lf 2105597) (lf 2105597))) (node (node (lf 98966516703378) (lf 79170474672144) (lf 98966516703378) (lf 98966516703378)) (node (lf 2072763) (lf 918839882737614912) (lf 2072763) (lf 2072763)) (node (lf 16577798375) (lf 127552475971592) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 1098976173398310954) (lf 3162419) (lf 3162419))) (node (node (lf 778255) (lf 1116991671687872536) (lf 778255) (lf 778255)) (node (lf 180325813092360) (lf 860288693024784392) (lf 180325813092360) (lf 180325813092360)) (node (lf 7852679251) (lf 101158828146700) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 136352529055768) (lf 872488965) (lf 872488965)) (node (lf 16174817455) (lf 1116988373152940072) (lf 16174817455) (lf 16174817455)) (node (lf 48933972254741) (lf 1098969576328912934) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250171) (lf 7453313349478921994260) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 1116998271643877440) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 981880382318870574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 134155989409908) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 127556502716452) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 9150395787665754980368) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581247) (lf 8855401031261475225664) (lf 1581247) (lf 1581247)) (node (lf 136355549880548) (lf 828737104132898824) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440961) (lf 8117450195821876772914) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 927853678659469336) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 105014500835340) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 101162317971468) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539313) (lf 990899677409542212) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2617434119) (lf 98960543219752) (lf 2617434119) (lf 2617434119)) (node (lf 6863008549520194945170) (lf 864793387331960872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254360244374) (lf 127556168073266) (lf 135254360244374) (lf 135254360244374)) (node (lf 16980549853) (lf 7748542319452104507412) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319057) (lf 138549404860500) (lf 1319057) (lf 1319057)) (node (lf 66524279119913) (lf 8855301945472603127860) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 666607514057605128) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 134155988795428) (lf 3424537) (lf 3424537))) (node (node (lf 10537361555) (lf 9150548910053085855760) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 8043744298613848326220) (lf 614467) (lf 614467)) (node (lf 13429788193594314358860) (lf 7748542312855034740744) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162443) (lf 7305793459875714990136) (lf 3162443) (lf 3162443))) (node (node (lf 10773132748219717271556) (lf 1117024657037197336) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12322920488879339946054) (lf 134148203995148) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135041812513980596) (lf 1098989367538040844) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3391869) (lf 1044956073385754698) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541666230281) (lf 819750800632234030) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363446580124630417428) (lf 1080976068271767592) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 104576584825608357357895706) (lf 1098986074036666436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 127553281818644) (lf 2105535) (lf 2105535))) (node (node (lf 46730922074131) (lf 963849490866044944) (lf 46730922074131) (lf 46730922074131)) (node (lf 136352328261814) (lf 9298276004821570879540) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852630117) (lf 828737101985251336) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 1044942876830105638) (lf 3227941) (lf 3227941))) (node (node (lf 10478164980977407000588) (lf 113254932480024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5839118407) (lf 1135026961187029076) (lf 5839118407) (lf 5839118407)) (node (lf 8855513644349823500462) (lf 127552476512264) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424597) (lf 1044950574619574328) (lf 3424597) (lf 3424597))) (node (node (lf 127005875364007) (lf 7084360458003596869660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679505) (lf 81371108990996) (lf 1679505) (lf 1679505)) (node (lf 66528305946681) (lf 801722100888141844) (lf 66528305946681) (lf 66528305946681)) (node (lf 734172510832263184) (lf 134155988795480) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1204357) (lf 102265520603160) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 8855355975473992138780) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610195) (lf 860288695038050342) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 127553281277972) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 100066497560630) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 7600869301964008489006) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556749) (lf 120952655151192) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105585) (lf 882806686598234148) (lf 2105585) (lf 2105585))) (node (node (lf 1237015) (lf 1134986279256391696) (lf 1237015) (lf 1237015)) (node (lf 1581213) (lf 9150503900445091135552) (lf 1581213) (lf 1581213)) (node (lf 16040911015) (lf 7305712368694143107080) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 127555697311786) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 100061195714584) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 74772696784904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 801731996492808204) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 1044946177378304068) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1409392645) (lf 85766403588124) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 918833285130780712) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 107758515421226) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889558125) (lf 1044936278552281108) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892968591) (lf 1080976071694614604) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 6863008549512073887796) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 666607512983797768) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 127556636950564) (lf 3375377) (lf 3375377))) (node (node (lf 48932092846101) (lf 7527136352371890192400) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 9002839845076273135624) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 9002902918560800620594) (lf 3547567) (lf 3547567))) (node (node (lf 10805813393) (lf 1117004865827602456) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 107764957872140) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 945863679390810124) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309941) (lf 1098986069003436100) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10134560903) (lf 105557613084712) (lf 10134560903) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 918839882200645672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 127556168122424) (lf 8120901719) (lf 8120901719)) (node (lf 1056879) (lf 9002920916466635718676) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 1117024659922944112) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 9150503893848021368884) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 127554489237542) (lf 3375389) (lf 3375389))) (node (node (lf 14698111123) (lf 864776894657298456) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 9150566957436944203852) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 9002920909869565952008) (lf 7584210991) (lf 7584210991)) (node (lf 3375437) (lf 8117450199120411656248) (lf 3375437) (lf 3375437))) (node (node (lf 10773348927598900822020) (lf 819740897712603164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 81370236141588) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 1098993765584617484) (lf 8121147447) (lf 8121147447)) (node (lf 3539325) (lf 1098989367538319434) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79790579942186610048679940) (lf 95668451049518) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134702591025331) (lf 981897974504865832) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 108858027212870) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 801731996492808228) (lf 2023663) (lf 2023663))) (node (node (lf 46731190542357) (lf 1134986279256260624) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 8855301946572114755638) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 945830694041714696) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 1044946175365038118) (lf 3162407) (lf 3162407))) (node (node (lf 10805813397) (lf 136347495235608) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575865442498) (lf 9298276037806919712880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1657395039200723052) (lf 747678904554258444) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539287) (lf 101162318233656) (lf 3539287) (lf 3539287))) (node (node (lf 1035927981061849222) (lf 9150395794262824747036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 105015708942372) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872496543863466033208) (lf 945837291111481364) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 819744752043212816) (lf 1098999263142969436) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1204359) (lf 113260637044760) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 981870486714220572) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 909832139229970470) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 7305712375291212873748) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973579) (lf 1080966176089964602) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669479) (lf 819750795330633774) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788973043788) (lf 7248535640) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3227907) (lf 990893079265738788) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 6715425569931664982032) (lf 5838921751) (lf 5838921751)) (node (lf 2072757) (lf 8855365002464456196160) (lf 2072757) (lf 2072757)) (node (lf 9076870068535266164902) (lf 8117369107938839773192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 7231952437086679138354) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 1135007169977434136) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 127552476405768) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 828760191729549324) (lf 16443662515) (lf 16443662515)) (node (lf 3342701) (lf 8117513256112264724548) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630683653) (lf 864780749122306076) (lf 4630683653) (lf 4630683653)) (node (lf 63225878454323) (lf 1116991671687872552) (lf 63225878454323) (lf 63225878454323)) (node (lf 48934106587207) (lf 15570821162) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227553884) (lf 7748515297854340235284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 18143082815497) (lf 981897979403911246) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023607) (lf 7084387492795500675124) (lf 66524816023607) (lf 66524816023607)) (node (lf 17181671584) (lf 828737101985054728) (lf 17181671584) (lf 17181671584)) (node (lf 3490065) (lf 990907372917112868) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210772) (lf 9298023783451228373008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1441222253865320480) (lf 8043708269816829296716) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 137454927306954) (lf 8117450172732132589576) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293509) (lf 1044950574216921138) (lf 3293509) (lf 3293509))) (node (node (lf 1335331) (lf 981897974504865816) (lf 1335331) (lf 1335331)) (node (lf 59929625468941) (lf 115461539381260) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676543674628493180980) (lf 107759387836428) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3408249) (lf 108858899628102) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355835527) (lf 113260637044776) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864371) (lf 981890277923356712) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 945863686705791044) (lf 5973385241) (lf 5973385241)) (node (lf 1007711) (lf 945837292856688660) (lf 1007711) (lf 1007711))) (node (node (lf 12013707411) (lf 783705503086870544) (lf 12013707411) (lf 12013707411)) (node (lf 94300641436780481642561560) (lf 963869282075836468) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1892515) (lf 666607517547266056) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 9002812839971183280166) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1080949679992307736) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 9298276018015710412876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194343) (lf 9002956938666584981512) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 891813887195267128) (lf 3490127) (lf 3490127))) (node (node (lf 56628003282983) (lf 85767544438812) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893165199) (lf 909808494965243924) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 127558113525772) (lf 16712130775) (lf 16712130775)) (node (lf 3539327) (lf 1098993765584666706) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9664798852) (lf 819754099167117364) (lf 9664798852) (lf 9664798852)) (node (lf 12416622741) (lf 119852807913512) (lf 12416622741) (lf 12416622741)) (node (lf 138003407855819) (lf 111057050468426) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 1098969576328445988) (lf 2105473) (lf 2105473))) (node (node (lf 46732801187861) (lf 7526974222785304559632) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845856947) (lf 8855355989767643299894) (lf 16845856947) (lf 16845856947)) (node (lf 16443547845) (lf 74774038741000) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 1098969576328855590) (lf 3457321) (lf 3457321))) (node (node (lf 270363) (lf 95663149137944) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 12818571352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194345) (lf 909808493555515404) (lf 16175194345) (lf 16175194345)) (node (lf 3391835) (lf 9003002001051137835064) (lf 3391835) (lf 3391835))) (node (node (lf 31338833174537) (lf 819740899725983772) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 111057050353700) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554745) (lf 81371108507668) (lf 136905775554745) (lf 136905775554745)) (lf 927831143100301328))))) (node (node (node (node (node (lf 155655) (lf 1116982327450206224) (lf 155655) (lf 155655)) (node (lf 1333096278779002888) (lf 8855301932278463594524) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1089990970954113218) (lf 120952655151140) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956185273) (lf 7231871355800711905300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5033287691) (lf 98966985932852) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 1080983764853276712) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1098989367538212938) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 828760191729549348) (lf 8658034753) (lf 8658034753))) (node (node (lf 99516339626117) (lf 864770297587630096) (lf 99516339626117) (lf 99516339626117)) (node (lf 1532085) (lf 9150503897146556252218) (lf 1532085) (lf 1532085)) (node (lf 7986798631) (lf 828737101985300488) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 1098969576329019430) (lf 3359023) (lf 3359023))) (node (node (lf 221199) (lf 927840484519739416) (lf 221199) (lf 221199)) (node (lf 180325813108804) (lf 860278797419986952) (lf 180325813108804) (lf 180325813108804)) (node (lf 2105585) (lf 81371108376588) (lf 2105585) (lf 2105585)) (node (lf 3244381) (lf 891820484265033796) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1335443) (lf 117660831105048) (lf 1335443) (lf 1335443)) (node (lf 1433745) (lf 9298140883638609985564) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 127556167974950) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239495) (lf 963875884313002048) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 8855355985369596788782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766861) (lf 120953527591004) (lf 139103053766861) (lf 139103053766861)) (node (lf 3350935) (lf 945863679390810148) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 810727103401459728) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1080969471202066496) (lf 516155) (lf 516155)) (node (lf 131957033582820) (lf 7305739390291907379208) (lf 131957033582820) (lf 131957033582820)) (node (lf 3350935) (lf 7305793456577180106802) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1080969471201902616) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 105013292728332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 101160975794188) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 107759388000324) (lf 3457393) (lf 3457393)))) (node (node (node (lf 107762072748165) (lf 1134992876326379548) (lf 107762072748165) (lf 107762072748165)) (node (lf 92487031319405306755432466) (lf 1080963973643681832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135254360342726) (lf 105015306551346) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599005) (lf 9002893894868871446548) (lf 16980599005) (lf 16980599005))) (node (node (lf 1224996691971768328) (lf 117660831105108) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953542169) (lf 864790090139303988) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 127552475725832) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 127558113525796) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 8043708236831480463376) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 1080976068271833164) (lf 17248559289) (lf 17248559289)) (node (lf 13429734148749317144652) (lf 1044943974328483848) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3375433) (lf 9003001997752602951730) (lf 3375433) (lf 3375433))) (node (node (lf 1368227) (lf 136347495596056) (lf 1368227) (lf 1368227)) (node (lf 14832738501) (lf 15570034700) (lf 14832738501) (lf 14832738501)) (node (lf 9298276040563618513076) (lf 990902974870536204) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3187075) (lf 945866978328461386) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 138549404860456) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325255864357) (lf 112155823800360) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 127556502937668) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 1098959680724205588) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 918813493921251344) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 9150566944242804670516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990819) (lf 747672307484622856) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079))) (node (node (lf 85837127537679366701088780) (lf 102258474024984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 1080981565829988436) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 1044956068956569608) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 9002920936257845018680) (lf 3277139) (lf 3277139))) (node (node (lf 88859811120682653817520134) (lf 6641611578635998052380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974479) (lf 127556167827476) (lf 1974479) (lf 1974479)) (node (lf 16577781943) (lf 134148204101644) (lf 16577781943) (lf 16577781943)) (node (lf 113260637044803) (lf 127558113525848) (lf 113260637044803) (lf 113260637044803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450738200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 918820091528314908) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 134148203995172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531563521933496) (lf 9002758786880050085908) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944059559947) (lf 1135006073083625524) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633159703) (lf 1135039055815114792) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605901) (lf 127557443248210) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018097) (lf 127555294609444) (lf 17249018097) (lf 17249018097))) (node (node (lf 98966046916740) (lf 963849490866176016) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980074653) (lf 7896125303430559924288) (lf 16980074653) (lf 16980074653)) (node (lf 15638257863) (lf 1098953083654062088) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 882806686598234154) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614215221262) (lf 1135006070465789976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 107756703219724) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 7748542345840383574084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 138549404860440) (lf 1409359877) (lf 1409359877)) (node (lf 1581201) (lf 819754091852234792) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 105015306240042) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 1135012670153392192) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 1080959575597416494) (lf 1515577) (lf 1515577)) (node (lf 1135028616763637916) (lf 134155988795487) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3244301) (lf 107759387836452) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188949) (lf 9297969740255699828752) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564859) (lf 9298122889031309770816) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 8117396129536604045320) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 1044942877635412018) (lf 3473729) (lf 3473729))) (node (node (lf 2214797329) (lf 112155823800344) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 12818137100) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 1098979471933243404) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178869) (lf 9003002007648207601732) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4765048839) (lf 100066497314856) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273753084066) (lf 918836583665713192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108003719927611542) (lf 882810542673657912) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975708) (lf 909808494495481876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1204243) (lf 1117010366271782998) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 9150449850652492824628) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 666607514460258312) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 134148204101668) (lf 3473689) (lf 3473689))) (node (node (lf 10537361547) (lf 85764591550488) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 8855401037858544992332) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 909801897425715208) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 7453367412465659838520) (lf 3244363) (lf 3244363))) (node (node (lf 10773348927599102173218) (lf 1135043453861691416) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12322848423038629232654) (lf 105013292859412) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135043461982748852) (lf 115454627168268) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3416479) (lf 990902975944425546) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1677860873) (lf 837765199141748782) (lf 1677860873) (lf 1677860873)) (node (lf 11363716797751741530132) (lf 1117004865827602472) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825607806998102042) (lf 1098986069003329604) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056439) (lf 1099005862360285204) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465171) (lf 981863889643962384) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328261812) (lf 837769591886659638) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315693637) (lf 882780298319003656) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 9002893904764476096550) (lf 3260709) (lf 3260709))) (node (node (lf 10478164982626875768844) (lf 5637472280) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630687948871) (lf 1117024657037197396) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974385) (lf 1099005861554978824) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 9002956965054864048184) (lf 3359063) (lf 3359063))) (node (node (lf 819750800901554310) (lf 7527082315773431414812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1974417) (lf 105014500835364) (lf 1974417) (lf 1974417)) (node (lf 13872528070710259515480) (lf 828743699055018004) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 89619861667856) (lf 134148204101720) (lf 89619861667856) (lf 89619861667856))))) (node (node (node (node (lf 1335429) (lf 105564055535640) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 9150503880653881835548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 882810541465698342) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615723) (lf 1098959680723828756) (lf 8389615723) (lf 8389615723))) (node (node (lf 9887797105876965343236) (lf 1080963977066709046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 810743596075876398) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995575837) (lf 15570821208) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105537) (lf 891813885987192868) (lf 2105537) (lf 2105537))) (node (node (lf 3691192343) (lf 6641611572038928285712) (lf 3691192343) (lf 3691192343)) (node (lf 2072769) (lf 9298077853035035983936) (lf 2072769) (lf 2072769)) (node (lf 16577781959) (lf 7453286321284087955464) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1098979471933243434) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 963870381587218456) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 105012487979016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 828753594659684364) (lf 16577896691) (lf 16577896691)) (node (lf 3178861) (lf 909834884116725828) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483134469) (lf 783715955829489692) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 927840484519739432) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 111057050353706) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 828743702544842772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 1117004868713644108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 7084369478396991160372) (lf 66524279136309) (lf 66524279136309)) (node (lf 2105565) (lf 74769206706184) (lf 2105565) (lf 2105565)) (node (lf 3408145) (lf 1098987168514752548) (lf 3408145) (lf 3408145))) (node (node (lf 48932092846089) (lf 864770298930003984) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441187619047669792) (lf 9298276011418640646208) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7181262891) (lf 7453367386077380771848) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 909824987169898546) (lf 3178821) (lf 3178821))) (node (node (lf 1319069) (lf 1135019264605519896) (lf 1319069) (lf 1319069)) (node (lf 59929625468997) (lf 107758515421196) (lf 59929625468997) (lf 59929625468997)) (node (lf 112434676557187077582389332) (lf 107758045659148) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342709) (lf 945864779305205830) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11208302727) (lf 112155286634531) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 927847081589604392) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 105015709368376) (lf 5973401625) (lf 5973401625)) (node (lf 1056863) (lf 945837291514511380) (lf 1056863) (lf 1056863))) (node (node (lf 3422740499) (lf 1135039058432458864) (lf 3422740499) (lf 3422740499)) (node (lf 66524279021593) (lf 927840484922605620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 7305577260705321746440) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 1098969576328478758) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 918820090991050776) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9298140910026889052236) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 945830694444744712) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 1044942878038065208) (lf 3359055) (lf 3359055))) (node (node (lf 1368103) (lf 864776894657396764) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 882810540257738772) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 15569977356) (lf 7986667575) (lf 7986667575)) (node (lf 3359103) (lf 990907372917162066) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79174032212100) (lf 981880387217866798) (lf 79174032212100) (lf 79174032212100)) (node (lf 12148170901) (lf 1080977167783411752) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139083) (lf 127556637941830) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 828753594659684388) (lf 2023615) (lf 2023615))) (node (node (lf 46730922074117) (lf 702640709391581200) (lf 46730922074117) (lf 46730922074117)) (node (lf 11585104751532957909018) (lf 9150449851752004452406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 74772696563720) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 9002920926362240368678) (lf 3211559) (lf 3211559))) (node (node (lf 14832378013) (lf 138546786926616) (lf 14832378013) (lf 14832378013)) (node (lf 963883583311200390) (lf 12818571276) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202318730371182) (lf 801722100888010764) (lf 202318730371182) (lf 202318730371182)) (node (lf 3211609) (lf 1098979471933505592) (lf 3211609) (lf 3211609))) (node (node (lf 8486322024707295297670) (lf 9297969746852769595420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 107764957872164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259286072) (lf 81369766330388) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 837759150552727568) (lf 134155988795500) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1335431) (lf 10939432984) (lf 1335431) (lf 1335431)) (node (lf 16040452239) (lf 1080949679992766492) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158341) (lf 909818390569893926) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 7748434233061047418900) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973575) (lf 918839888039215168) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669463) (lf 7527136368864564609070) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839352759550854397980) (lf 134153237332056) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3260675) (lf 127555697311780) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 6862999522521609830416) (lf 12282159251) (lf 12282159251)) (node (lf 2072733) (lf 9150512907644345892928) (lf 2072733) (lf 2072733)) (node (lf 136905372803303) (lf 1044932979212042248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440955) (lf 828760193877082162) (lf 3440955) (lf 3440955))) (node (node (lf 1237135) (lf 918836583665713176) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 105012488142856) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 127555294609420) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 945863681135755332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 864776894858919964) (lf 4630814725) (lf 4630814725)) (node (lf 32439284424723) (lf 1135006070465789992) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 15570034730) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347548) (lf 882786896731209748) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10035172900632860393480) (lf 1080977171206242382) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772715033) (lf 837768492375031860) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 882780298318807048) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 127557442355236) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252196339615170568) (lf 7600977371862391160848) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581241) (lf 8855365009061525962828) (lf 1581241) (lf 1581241)) (node (lf 68727060930667) (lf 1044942874816839688) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 9002956961756329164850) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 1117005965339246616) (lf 303139) (lf 303139)) (node (lf 12249052438445024641036) (lf 12818513932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104933028083) (lf 1098986069003108364) (lf 139104933028083) (lf 139104933028083)) (node (lf 3424633) (lf 1098987168514900038) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208417415) (lf 10939433000) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 1080969471201902632) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 945863680263340100) (lf 66526426865689) (lf 66526426865689)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959))) (node (node (lf 14161191059) (lf 810727101253746704) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 1080962874132299828) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 8117233999950018412552) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 1116978477548142616) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 963883575726997582) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194319) (lf 990866690986934280) (lf 16175194319) (lf 16175194319)) (node (lf 3539279) (lf 1044943977549709368) (lf 3539279) (lf 3539279))) (node (node (lf 30239724199943) (lf 981870486713860124) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714383) (lf 945837291984273428) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 120953527566348) (lf 16712130743) (lf 16712130743)) (node (lf 10939293720) (lf 9003002015344788996178) (lf 10939293720) (lf 10939293720)))) (node (node (node (lf 1138699) (lf 819754092724666420) (lf 1138699) (lf 1138699)) (node (lf 16443187381) (lf 131948912214056) (lf 16443187381) (lf 16443187381)) (node (lf 1126020867820241098) (lf 990902975072010314) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067577) (lf 97859890659364) (lf 8658067577) (lf 8658067577))) (node (node (lf 83417800140907063963435012) (lf 702640712344371216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260109979) (lf 1080963973643927606) (lf 138001260109979) (lf 138001260109979)) (node (lf 134155989721284) (lf 1098953083654012936) (lf 134155989721284) (lf 134155989721284)) (node (lf 3506473) (lf 1044956070969835558) (lf 3506473) (lf 3506473))) (node (node (lf 270359) (lf 963865983540641816) (lf 270359) (lf 270359)) (node (lf 5973270597) (lf 105012487356424) (lf 5973270597) (lf 5973270597)) (node (lf 1974511) (lf 945837291111350284) (lf 1974511) (lf 1974511)) (node (lf 3440987) (lf 127555697737784) (lf 3440987) (lf 3440987))) (node (node (lf 31338833158153) (lf 7527109337371195686940) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 115461539381284) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775456441) (lf 1098959680723779604) (lf 136905775456441) (lf 136905775456441)) (lf 89619862028304))))))
set_option maxRecDepth 524288 in
private def p26149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4032862c04506c5088e199822286c30d441b043a786aa0e9a1d0c35507410e7e1aa839e854f0cc415342ab86620aaa156c3310559101e1ab840686030cbc18041f5838e07d20f8c1c703e107de0e381f6849b0724126425183920942207c357081d10261ab840883df071c0f7437b86a60dea152c33105490aa619882a884ab072412a424f8392093a129c1c904a50df61a9837c86f30d4c1bc437586a60dd21bbc35306ed0e8e1aa83a2874b0d541d2440d86ae10327b2c3551ec941460e49050a0930cc48244549838e1522861c045202943060bc807c8d9b1f0436641f38a3607ca371c6e3031d42fe7048e0f1dfb3bf42168eee8b8f13642e346fb8f821bea38ac7c10e2942f628c85110c15088633d8221034902c605880af00513bae7758415085e10ac71e4eeb9dd6108c20f8e3e9dd7395c21b8f9a9c1342f477584371c1142f6217842b1c0d42ee0d690b9828e05a285bc4231f39055e0ab80ab03491b7e39a86dea16b052c30e83f508d50d9e02183668ab715742ad84e88f7f1f043df42bda16a42dc4b482bd12c942de16a82c3148142d616b82c105a62642859cb27165a0fd459850b1808201da6e6c3ad07763732857ce471f52105c7d050ad9cd63ebc2108fdea15719a4337864e95ef2bdc85545e58bca1132382c7270e092bde57b82d10576292257bca61057e2bda855c99b12ea0ae44d450a981be1032853d0a500ae07d2852c5190a2a19ea122c1c50489428e20b84211a75102e1ab80df081542861ab840aa13f0d4c28783789bbf071c28881f09b97028410c46a78a0e164c14684cb03ce1a9c3ca4dc78cfe16bc31d45658ad215942744dbd8386020c1074db99f4a0e047dd4db39b6604dc0998d789b67369c0988d80875736cc1d58db9075a377a1d5cdb31b8e0eac6de4dc7876236ce6e58dc7076e36ca84ed0210d59400e801909d213e2adc16a8abaa13f0aec1618acea13b400c4c68981057a260a84dc66f0cce184284cc6810c75425e1d983af1f59425601c9090a127070c044820ea12313bc1ae469b877613bc29a83490386020c01c820f0d360d7239ec78d0e79423e06a803b04d6108c81b908da0620402362c78d0d89422e2c1857d0cf51b1e39386c69ab335646b5841f1a7942261db83b91991421e8438435083a3572843cd59084635aa842c4d709b218c2841c4cf09a218c22e7c51b0b9d420607e8168a0ff19cc338866f03da0ab40cf8222a0fb155419580a1042d41ee2ba87cd0f9e1e8a83cc683067541de27885350386020c0ea820d20eb40843745073a0c61a2c33d50718bfe181c33d506f826610bc080506d8446022c05a83a2a0d70224106470d8f8e1c32757ceaf09ea13c47da4eaf9d5e13b4758506981d2103a148c329052107ce0e38063043a07ca833c2950b9d419639487078fb21c1a36bc7cf0dad415e2ea9056a04b15dc8128756a0c7188430f84e8a0c3071c0f945cf838e173a82fc187018541760a4846ca0b715542bb50598aaa076410c5057865207642aa821903120a4a82ac61d02960bda829c32f0c5e19ea1b2c04506c941462d380e904a13c462658f110a95413e131843701a6040a355c2d1057e2bc2309c6eb0f921aaa27fcf7309f63d4c27c8f7509fe369a307c6130cd2183a826c6a50dd9412e31b83bd0a95410626984cd06f13c463cb87c70f213a6e31b84350b7907560df803703a91e6629985468e9b14d42a347018e721a963dc87988d37410438044ff9d3600dc7bb81bf09d61354268834906b20eec27f86a5209640dc0ea8f1f1c62095c06e825305e23c440418535041e1c0434d87370f2e0d742da854a8d4b0eec1a484eb09a6134437486f10d361a943a6873d06ba40ec218841f1c623dc47b480df081a11942388f61010a14cc1cc504b838a13ac27c8e9b1eee09840ea50498bd2049c1545047819601e2822c1bf03a9410e3a690418f8e1cda81fc01b002601e281ec74d0f8e1ba281dc4f3007a10dc1ae503988460354081503789ea09ac0ea50358bd2049c2255033820640c637786c38f3e1b0a817c74d0f8e1ab2816c5fb0c0219ea815c1190ba6050480fc5f70a9b1b443c787c282270ca408b85d5052617dc38987d90f750436311848280fb044c00a810c80f701f4008807a8a93144414d805f03e912fe2a684bf0a91400629983b10a951ebe38687c70f5d1be62b583e0800b072413d900080030014000901e8d4f1a9c37c47438f1a1d0a814c56f0a4d406680c8700a04f19942bb87d7204b1f643d050238f8e1d321b4c35106d11d0634d8740a02b0d4480a50218f8e1c021b1c35106c51d9e19f82ee8d431a843b3470f8d421c3a80fc533072d403e3a787b90ec9402e0198031005a00ac805900ea03b152c80dc74d20331f1c3cb50178d0215da37bc7c90ded405627e8368a0271614293501181ba0442807cd8f201b0d441b3500b9b1e13ec6c846f58f8e1bd2804c0df02211aee3d486baa00f048c08f8028a00b028406245cf80c607d219ec325067917262e784d10b91400e8019005059e0adc4c85005a0062bdc15a89a8a0070b2415882c71335400606e859d04a13d960a7815307493d3e8008f6507763d3a800c3b5075e3d627ffc43108323dba0e8c1bf03a13ff602d805f03493fee7fc8ffb005a00c46b94ffb9ff2333401b8cb49ff300bc01a803b196d) (q (ReplayFast.packedGroup 6 0x4742204acf81422aee19e8ae101852a6687590b50ae928f636b86e293eb18f436fc6df0fa924b6038902a8297052c23644698a22015c8304319863228f434a846913ea2bb4567869507d60fbc1f38ad5125a2b6c03881b30146031435a86bb0e0e1d5c3978337067a0ae40fc865515761ee41e883d306622a641c8836d0ac22b9c57286230bd219ea576c31713eb27d45764ac18a2241824fac319147a0fbc1f3892d15b601c405189f5159e1a0c0d990de93eb28f418c83eb15aa0fbc49683e715b6028c560831513e92b06038849b0356024c05f86b70d761b5c397816b028e2b041818acf21eb1a0c19e50ed82a61212870c55307a1263603880c48633263418c867d147a1a5c8708acea1cb146c1bd50e187da0f8c4968adb0366429e03890e095d30524249861908d92636574831915aa1a3434b8acf15da150c2b987ad0e6643a40d8898c8af31c9c3e94319947a15e485390ed0632439456750ed95d228f485389f521da2b3c875872f0f3e1cc435e8689035a18cc2bc83a908d20fb449680710aee15cc063852f21e713c4878c1d521df41342a550ed862e429e2bc8a3d214e439418a8acea14f27d4574857915da1a048538acf21d61cbc3cf85770aa60f8c56d50a795da429c51e50d781ea05a2866c13b0da61e0a2bcc46921ae15e418f89f48af328f45748317159e06b434490eb0e621ca439786bd0e361e7c2b9905b0aee2a6432d830d1582051c17c9077044e433449645738af219542b950d795aa2ba457685430d0215e43d187950f5a1ccc87689f5036e1a041858ac10c36435c31e50ed95d22bb42a18681093618f430d8ac121d60c0c56750eb835a43a6344833ca1cf18f432d8574a1cb0fb41f583e3125a2ba456d807121c706cc34490e18146437e19e80c515c31af4398446988d20c7c57050dd89f214a286dc79f0aed43660a3816aa1af121c25e50d58c461212869c55306da0f4a866c071018d42d639987ac95c327d42348a3d131a42d4570892d00da06a486686bb0e5e423c86b4ae187da2b5424b8ae0a16b26344fa8469147a01cc86a892d00f633e40d484ab21a62b5436d80932169435651e807308d243540658cf8a1ab01cc86a82d121af0c5c56750d58352128c5708ae701ea11740a4814302d21b2e36b86caa1a706a42558ae115aa03d4049816ea11f0b4419b446988d2121c84790d1836e12f2865c6d10e6142be1b6838a88d328f44c6908f15da42bc56782ef0d060b440d887b30e621cac393879508d142be18a908f93ea2bb451e90af159e1a0c0d6833d0e621cbc35e879f2196423c866892ca19f0fd423550cd818a031c051809315b60f8c56a50cb80e2423c49650c98aa615da85ac6bb018d42be51e8aed13ea429e117892d035601c4112823115322ba4050868120b6412e82580c4a12f1d5c35a509599ba4246065807aa11f08cc1138ae920b62a6283cc559043141be062906da09615da835c6bb0db5417e350873aa0bb1864235446995da3a742528179095a36345738def0b922b8456a86191d4618f421183b508d1015638286e480a7014c02a81a48dc3003c3705057a0be05aa827c18f0f21412e35f87aca06f18643c6502b81460312802c0e90b4e094a74dc011003a04426e5c63b09da18f2110c33304411a9e0e086a695ef071c853435586aa41b23eec2c120ad1f6e22c902a8fb33bac85747d7805e41ba089c2c302251f3e2768e9a8f9b13b482547c9896242d23e3c3b5212d1f061dd90948f730cac6e542bd857a2bda3d9c32520f11ea60df908e8f4f0d24848478f8a6e41aa3c6c4b120b91e0601d90368e6b00f482741cd837e073210bc32b042d083e0e1820e841b070c106439b869a0e6a194c1b320090a4e194829283cf07040f341e5838207920f4c1c103d108661958218872f0d341cb41d3837e074a0e7c1bf039d091e0e2824684870714121433b864a0cea19cc32506710cde192833686bb0d241ae43fb869e0fea1b9c34b06e50fde1a783f687ff0d3c1ff43f9869e0fe2236c4b108d90f4625a83d088d312c423447338e6a1cca392c7350e491b4e39a86d28d7f1cd435f418f8f1e063a36ec78f0db91d763c7875c8e4f1e3c3c046bd8f1e1af2368c78f0da11bce39386f28d671c9c359400f8f1a003a358c78d0d611da63c687688f3f1ea43d3474b8f521d2a384c7a90e111bf63d486fc8edb1f043b647118f821c423b9c7c10ee51d263e087488f2b1f3c3e6477d8f9e1df238ec7cf0e391b9e3ec86e68d471f64351477b8fb21dea3b7c7d90edd1d5e3ec87568e371f6438d47138fb21c4a3c9c79f0f651e263cf87888ef31e7c3bc47198f3e1c623c3c7b90f0d1d3e3dc874e8d5f1ee435747778f921dda265c7c709951a663e386988ec31f1c3b046658fba19923c8c7db0cc91b9e3eb866489971e4426546e58f2a132a370c7930995063e373818e8d531b940c746a38dc2063a028c6a900a1003e351800e8d3f1a7c007469d8d3a003a34cc699001d0bde19382f685f30c9c17c446f896211ba235c4b108d510fe259843e888312cc22043cf896a0f3a1e6c4b507990f4e25a83d2872b0d341ca4399869a0e621c9c34d07250ff61a783fc86cf0d441b350a986ae42a2833c51b20cd424e29b9092a0d3169c834503b869240ea0eac4f103a94156193905486cb0d441b250c789f6) (ReplayFast.packedGroup 6 0x1ac435283990132152c0a481ad184743d460dd12502d12e1e1b38bd3184e3f2c60b8b8718360dfc6114b8786ce2f4c6138fcb182e40ec02c8b87070a308a81dcc270a1e0d9c5e98fcb182e308c81d842b185613e4809503b984e143c1bc83d5183a0d9c5e98bef156a095c7e58c17007e13dc82286f10e7a0d741d68c289f9713ec1b24c11810a2c1637886b1013122961418c2a86cf2c141b38c2b085e308a1b3cb0523522fbc01d8ab504ae30447e58c250866305c27e8367114a1bc436280ff02c62eb2044c0890a6e0e627e5cb05184610b460b8c1389fa3082608d1a115692de60428098960b46a45f7803b156a095c58286e90de21bbc38686c50f26040c080918b16f246846154b79814a06b455a8257233216f42dd868305aa0cec60a872d04e61c546098fcb04892c165f7803b156a095c8c49044914b2e1c5f7803b23122fbc55a825703a607fc13f8c148e2f0edc61442dd8dde1e4c2dc40a5984e2fbc8c48bef231e00ec55a8257208a1bc481d8c2b1822029418e82dc814b1b148d48bef007606fc55a825716f20cbc191833106660cb4080810303522cac5828aa115e622942e18147022e2ca47e58717031e029c052800e982318cc8d382dda31e40ec61591ad182e13e45f78ab504ae00ec82286ef0e321bc4358836107522eb416e918d182146b62168c2298430f1c1b042dd89f2463c5f78ab504ae03d413f8c151846105c2168c21182e166c2e285eb05ba07fc8c18b86a34f40ec6158bef156a095c8c7803b208a1bc436291a90202468613f8c15026a308a81dcbef156a095c8c7803b208a1bbc3c99199207630943e78c28a07746645f78ab504ae463c01d90450dde1e4c378873d0d8a468481d8c17235a469a8ccc58f2332304a8d6c3c72359469e8c791a906620cb48d38af2a35303540698c21234a304a8d3cab504ae16ec5f7803b020246a41618c14a3432fbc55a8257231e00ec82286ef0f260ea48d091a71826163c8d491ad886e305c8d5c4fb06c146a655a825706620cb42dd85eb05d9469e1398ab4a34316a45f78ab5231e03ac60a8285234a30843d48131170e46845d651a5865e0cc48d1c0e90b4e09528d0cc2907520eec60b919f89f646760218368a3330cbc19885890b1a09540748c20a31f2eb45e98ab51852465c5f78283185613d413b8c1304ae07548c791990dda18dc35285471822075437886b10dd2408401b90771b7a020c8c682f30aaa025c0d587b902d21b74385519b808a431a8ccd19717de2ad412b81d5231e43ba8cbc535182146568bb8096a31f0eec60b84fb231d464e199832d22fd46462ce824ea31f0ea41dd8365182d46360418098a2ef1abc37651738076040481881d2956b0cbc198832d22ee2fbc55a8c13049e414489e91730b3a30845e98ab7145e30ac3d482d123192ad65f791770cda0cc433b832d156a30ac1308ab7145e45d460a82d30c1a0c628bac331065a0b9255acbef22ea2ad427c8c26956b0cc48bb833315260cbc55a8bef23162eb46148c11006e075410582090de21bb435886a5231e0ea41dd8361182d463e197832d0a960264319815d064146361728c14a3172fbc8c4c4f1185145de198832d05ca45da8c3c4fd06cd1ede2dd87b7230b1bcc822470f81721c3a8c1c4fb06cd4606199832d019645fe2c28234a2fb166c8545177a2ee0cb460a917ba2f60ae415f8982a2f7258c15d8a32a2f319b433b8608a2ef2fbc8bad17318260cc4196825904c2305461582e70c0a309a8b9c32f0662093c89e859d17a630ac1358beea2e30cc4199805703dd45be193861b0dcd2aee34481b3157545b686f81d0a2271694889516b8c3618f22f7c5d308aa17ba88ac0a9222945a61dd8e3ea2cf01bc69d5165830e11b28b1c61303a54586348860ca2bf1a44868515d95c20cea8adc14722b3186c17b51578bce0ab24fac49b13e9092e803802904960aa27e7c79f0db53f2e16181170baa0a4a7c9cf7f0bda3fda227c127089d039e1d587c71f260eec7e740e381ce038c0d24dd99f9637641d78fa6a2ab124c1cc51538c32122c84c515183621a0c163833aa29f1a0c30c848f220545360379122a1030be430ec71d0e55052e30e814a8a5b052424690808a5714ac266852ca0af06ac35e86dd20ad448689080c2a23f06ac079806f223e050a8a5c04903cd45260378140a28f03cc0d48168a28b186431e5143a27205a28a0c11f054944fe11c9054a27b0374126513b824e1132836c55320d943f687e875aa12f425c062506b818a41ac0b451398dba1c8a4fac1470c3627d40b55137812e2b6e359873e81df03bc56d513580860d8a899c6cd0e5a0cea898c4cf09be172a897c4f90b9544b63cf8572a257036c3705129835e01b40625127867a05ac892c6dd0e611c3e2b78234829f1c3c34f414d829a053c0145123822e0502890c6bb0d511d663be8758a0df01c4837511fa1f2031288ec4fd0b95446e2a591198d661e7288bc5e10cf544562ac83d0a227168433d42178ab2085a888cf6507c1443e34c86e9208944363a4838aa21719d41115109828e186c17c510789fa4032882c68322070cf431e91018f2a1caa87fc54f07a543f63b98440a1f701bc0624a998d122a6287cc6cd0d7143de0c38abaa1bf1bcc39f4aed872211b2573d0cb02812b9605483d295b705140b44ad58bae))) (q (q (ReplayFast.packedGroup 6 0x16ec22c83c71abd12fe25f804319f514a61e38cf8897f14a41b7837d097e0f1c1b784230b1a03541be83a9008633e41e08cf3010a403a294c36f00860df425f8533078233ca25fc4ed0846163406a83a9183a010c015826b097e075484686350c6e1ba437886ef0ec21b143c983fb207216ec0b085eb08b21f6c2918d5f05ae15bc1e28c270a66353a1b7c37d078e01140218ce506fa337c20d836f19c512fe27a85290bd616dc3d886a5205212fa1b7c043008a33342c684f5037e0ea4008834f07820f1c66c8cdf010a14cc31b87cd08ce3c443cb850106dd0df660e836086df0d3c811876109960e6c1fb83cb06de10ec1be8cd69e3706fc3c04c1d8086011427e835f09f6307421e4e49a0c2341260ecc1d084639220bbc17302ed2fbe29983b5072e2fbc8c44e4981aa134427584cd069e3fdc7668de51ade392478d5189810a0ed404b4f1b83aa1ba40df80d500560d3c8c48f0500921a640418f1aa3130044830821120ee3c6a60ecc1d1cc505de0bb81a497df2fbc2a34397810a14cc1cb40558a6a015480e4bad837e2eb280ec5351b791b1e14a81f4872f0ed41cb443d89a213ac266802b002a004421e901d0d8e3fb2724c1bf0056005412f826523763d247c082951e0a07ec0248f1b23120742363c0d509d600ac2c68feb1d8635840df826b0d8e1e041fe86f10dde11943628793207216f43e7815d0c6612bc7f346c784d61dac36386f3020201cc0e9443d9cda39bc6fd8ce11b0a46d421d837b1c9210f473151b59cc646d41bd83831c9146d62c683f31cc640d48da81d50dd21bbc3b0879307f616ec06d85ed1c4638d41398250a36b095c13082511c4540761f991b506f610ec81a91bd203a35b48db8ff6a37b379466391b7826646da80ec0d5237a04cc80e51bd81aa46dc76691bb211b42340ea51bb84ae097c1288f48a36f03542c683fb0ed61b1c080825704c609ac1288e8ea36b46d475a8fc51a8e04cc3d451b581aa10f41c1901d9ade33ec2c681bf07f62eb65d68780983b105c20a8e6e889f17a42274bcb899e13341ea83791763006c1d14baf807e41125d5c0850a660ed480e83968def00dc0188cbe8dd71bdc3754ba785060cbc196817923692dde2cd8b0188e242a2577d1af0be505ae0b58bb493fb091438686e882d72eac0438bb1174e2ebc069825f16ee13dc01f8349236e30744fe8bb304fe05ac5e549fd814a0704197832306620ccc196828903f22bbc54e8af303a60bcc109820906360c74378800f13fa2c0402681ad21ea46e63518728983b0294197833106662ae455f8c1d152d46de2168bbe8e6b06b489342478c0a0b9a0b5c4f7007e02940e087810b1e034c37486f10dde1c34362873d0f260914123873502020d742de85bb05120a3417981a908c2126c33f816b0bee1efc36c4c1d841213dc01f8349038207640ef8c1ca36b193419051b3982a1e428d7c7330f8946a634385f30f8a1ccc19d51558d0e0cea895c64d05061722043c08717551b0634c86c0a01f119c1fe900f0731021e11b808709ee13d481d827918d92ef626c84d10a51021e7e58ba7010e2ed4052803f03f209940e986f10d8a46945de80d50842040409a8bbe810f2ed47e58ba7014a00fc8d281c116ee2ef45d98275179609ac043878084eb0cbc198859d04ea093a043c58d084603541a780a503820c8c37486f10dde1d84362879307f60ff481c81010b7616f422c85d3023218642498149035219fc2fb87db0f860124393818f0d32021c2364fcb865e0cc47e5504d8466149a7e5c2772279323e199832d046931de29a87cc98cb119c1cc4c27839e2e1e8268546914b0044266900c814b02948b88c271952309c5e291af173600c45c383a909e246c47e58c81010a229437486f10dda408c35886a5073202642a5849319460f1c8d48c64914b309c8d891af09e202944528c77009600c41a581bf03420cc433b833303aa07c48aa84d90a02313412f8be7089a102c647859522553f2e5c383c1184e3f2a8d8c535187946be6138c08a35b1c0c358918ca353309c05288a5070231da5c3c0a50e2e2e1a5ffc03f00662e125f9c0d301aa2fcc8d28bfea34f020c61951a18bd6148a849c53700aa424a8cccc6509ee30225c3cb871f973f2c052519781b61a622a6c54d0279463e2388406a2f745ec517518b8bd6400c1748c4ea313020c55a5155865e0cc419981ef003a095426c81f0a0770cbc1988c6d2322310a7e5c8a518ca31dc8b88381173530ae088831f0b9930a60418096970f02941988333170e13340f84c278e2e0292612c331065a0af260ec6990dd2074a60bc4d707452e1e5c380a48c27184c0e84c15896a02a40c74bef879602e42b783f097a713d46564bad8ed21bc25c3c33106660da400881ee956b003c37848a586620ccc28d806303ed1c5e19883331bbd0d9e2789045209a4002052c0a5182e309c6128bef175a00dc1b386e90de21bb481186b10d4a2e1c1d483c1185230742789197200202148aa809886cf2fbc5d68ab504ae075461440a5984e309438b8c27184a0d9c5e98ab5014a10c445240a597de00fc27b836717a6029455a825706ba1cfc39d86f30f26074c13e8283182a30ac16991990b75309e2438367014a2fbc55a8257170e0ea41e383c3182e30a45d68c1d09ee00fc8cb81d5010a1ba437886ed2046) (ReplayFast.packedGroup 6 0x2e5607a816c8d972e5404c45f38d9604e22a6c54d0be54806011801d016d474e09382ac887f047421f49f3a402474c4f9520181e603d456f51d381f2287a745d1d31d1648f476644bf897e480291ec26304d63a3a91dc0f3144143f687e83d295db052457652398ca647ba91bc46108ba2dba91ac121081948c62308119246148ce07a882688ff121423f8155214148c61b685d308811ef63ca87bc9d17474c6fd4e1d9c3a3a2a90ed21d0d9148be2518484a2c706241e94db99b72358203ad16300e948b601f835ca45703940d24da59e9e36b46d183ad1b4948a66b68d51076a331a913c50906e548961d687a6a447049c155474787a61d5c3a3522188b616b42fc521f9ada3ec41c08fc282271184089521d8e260a4a90dcfd11bc60ebc7d852199c06098470751ff81ca47fa90bc1ad0f6540f63be872a9f7b038c2064f8b806e30a48bb81d09a933e2c6b18d4906fe35027c5cfbd1f160e0c7d34fbd87020e147de44bf897e339412f8d2282fb40f41cc416d82da05f40b741438bf21f0c368813f828605fc09f5215830a05a2909c26b086e33aa908c9a7059e2cca907c2d7134d483602f81f4a41725cc52f82bb148d270622a845b13813ade1318dea9d173adc6f982631d15482680282aca40f129c327520582b20c02901c06320c13ace02f8eb2a03f175480f914ca40312fc67f51ff85f6094a8fec6710cd647ee255864ea3f319fc2d785f2a3ef098c73a4eb3853607d2752ceb31d4a33bc1bf8cf09d4b0e0c1c28ea4a3eb05e4868510da21a1d6a8f9ccff07023ada759ccf71d520e0475951f186da42bc220876f0e8d47be1b68440a3db037412851eb80b2427a7eac7bf0f49379e7da8fd5075e379a8f4c05906f1479e06991b48c2700c4309508d806e4232849c34d2125392e0d98e4a8a6311542985171850601f28a6c1af22992b3e0d98ace95ef45c457b435586660d528e7c0e5239d33ae27b8ceaa3cb00dc0e84cf3807233ca8bac28122e930561958c14a11f06bc84750598656416237bc03f0ded43d60d690f48f830d243e0478f83861e3a8f1c0830a6a08328f0c471074944ee2f4913aa3bf142c286867aa3bb175414851db84ca09a467f44018c4e10028ecc06106ed120e0cc819302f510060a984010952120a8ebc539074d47562898378a0cb01740d24e4b866e41943dc40ad836a02b40d24e1d9c3a098412f8e4a9c3b38741358f34a3a7474c7a4826b1c45474e130825f1cdd3e367c682611e4d474605281f918a9184e0fd861300e9473e0ce91cda226094a413c1b102792096412882709d1472e0d681b3036223628e4c7870ec928864af80f91441471e8e391c9158e03cc4d151c981fa03d44c151c792aa27b407c8a04a38b154c3da51c38ac613a28e0c0a30aa60f4a8dfc1bb0d2e12f28dec08d08f20e92675c03f19d546ee33586710c9d46e63458608a36f06b486c51b58b1e0912233c27f0ecd0dbe233836f02351e060df878120ea1e3a3a1c7430de145b614a82e6a24f108c2dd46c7852a094400e86c68e030d242188c770e021f02881c023021143de19f8234a0d706ac83550e5a0460e5a86fc3c72269436e0bc8110a0d3173413f8610a073037412950338b3a037413d8252975f13dc5d74adba31a2b6c3d3502994b20aec522500fa3720cea788c4d106d1392634e874f072d1f6e16b87da9aab13f46a7c045201933ce1d7835c99d70d7486f8bae99b316741294cd7807e45b41ae4cd181ba043a10bc0a9042d319634485530366309e3da833a972b1abc34e47cd8d120ce23dad0db0e5d1ec6880863a8ed3037c20446c386ae41a234fc33f05d116de24d809303561a0487b91268a63174c34382d50a5f0cec294c72d0f7e17da280c6830c32440a263c06321c90fee347861086e3038c85041018d8a1da4080845907f5046e04283b318c901462658083038640846de820d069e1d8434c83fd07f6046c05381e306e2415438e8050897f12fc1308263199912fe668826b19d50dbe26383fc80ab010c1f9837d06de01541e3908680ab010c02a8cff06de03541be83a90056005428085890b2a348c2988d55078a35c46b581630a5212fc35682572042094c178852e8a630154021836f06fa16dc0b185308b6f021402a804300561404263837d0752026435690230732119c298452fa03a343a280c04300aa343c02180550a0235541b7837d075200ac2978531878e35aa297c0d502c6119c8c683fd0ec21ab2280c04300aa33fc0df836f06fa0ea40158011069e0f146b88d6b09e214a435686b120421bc40e88d0f0a6a020c10684cb042207742808e488a53058c8c68d0e897f40cc0ea405586de16341be8043002a0d3c25f84d90a0214bc67e80550b1a010c01585310f6a1b1481c81630a5114c602187cf0a510156276825704c633ac12982f119d2070c02a452f8a02108c2c680d5008600ac1a781bf04d613d42db81d5211a1ba437886ef0ec2132c362879307f60ff429785330a6240e43e785bd0b7612cc3c6863508b2174c3938b950f2116de27a826b037e0354021802b069e16dc6b685110a1e340c6a4804f0d3e02141e08d52897f307402184bf202635b22dbc4230b1a03543c986c30d4216ec08083fb08b2358a25fc36f0846163406a837d008600ac27684bf04d6075484686e90dde1d843c983fb0f9e)) (q (ReplayFast.packedGroup 6 0x13d43db4d1b9a3634541bf8d12a47b16b491e459f8b46167c33d531788363a9a75ec41f1d794c5628881f4a62706a40d588e68f7b1ef46e345978b32165c33d531189f63082987c689260126360d9898ca0f302a483c4c5398a60692986c55903b21ee2985c6d70e560cda984c5db0bb213a2983c33b03121cb43669148a29b06cc15d9133229945760d9915ca60b174c22c85f6a607177c093922308960ab41709004a31346248178396a60306cc036915da2ba03128a4c1af2291432e865927ea5ff1a2c32752fd80824b7275bc65f0aed39fe75b8e7ea5f716fc8dc51d186620bb415e91d117e91116222806106f54be62ee844c95b70eec56d52f78aaa028483752f5899a13449259235081a00741bc52f386ea49e4978c5170cf54bb68ef8522a483490497652899f524a246b252ef8d2212f2976c319150216d454852eb838e088a974c017003e01e2973c1b3258149b693692dea217442c15652e580ba0dda971c55525bd3f560d9833c8bdf15547ea85eea5c306cc34491c506794b7e34285768883154c34285770f4a1eac3b98440a063457406141d3898e088a07fc03b03a640c407f44418eba1102932c4dd24c93f567ea8576a5bb016403c52db8a760e7a904c127227640d49019208a5b30bbc824451f8a42147c831500f95be2b1c4938c6515ad2ad62878526947b06fc0fd8049027b2ad40e6412d835204b4098812b201d04b60d4813d02d204b451e52d586a64b52955c4f7255523ee0d788faa45f188c9174ae58ab22b92911c5e92445480e28d9202820303540804c2b850630aa8eac3db23a94b5e16882d3138d4b5628984e8a5634ac496b92d516294b5e16982d713414b5616889b48a17142c27d8526a5a70814968c6fb0e5915b6285856c8ae306c42b852cf8fb23bac21684131cbd4b368658336a597015c9474eff9ace3b1c0fd8efe8a2b14540f845718ae249fa57acaf5057e269a6ccd2c31b323b52964c96b14aa0aec52152c781ea04f2962d2c71d424b1467e52c7a58e4b140fc8d02a58f34cc0fd8ee4a58b07fc0fe8e7a9b3307ec83b8d989a1741dc68552c39a1a41dc6634f039e063b2c0fd8d6ca58315c487452bf80e6050295ec3811f8914c60d885308ae342d42b852bb882e10a47ef52b9885e335295bc4310832357295acd9103f63662959c1ff03f63b9a370c1fd1cf9013e02786e09bf33af46fc84231d914ac64b58a6f05aa2952957ce291c72107c71752ad9cf233ec680cd3103f2340273cd2ad03fa07fc73c52ad9d3e3b8e0fd8ee2a55713bc76552a989e213dc7d8528f8a2a41827b7d28f086e10847b7528f9eb6108c7a84fef8b1a163c68c4ed7a3ce3b5a2dec58f0b793b5674181fb1da93f96209842b1ab93ed67f28fa71f6a10547cf4fe59fde104c2158fe49fdf3fbc20f8fda8b4f169c94752a789ee3e2a88dc5350106446c04b52a589de3aba3dac6890f6a43aa39ac1470e6946be34391af067519e633c92a381c61022950c6750a26492c93c4e599cb2107c72045718d1215c294fc5c30c15477685a90e8a27318640a4849308d5415682a91390a593e5e25187c78a720f5c1cf43aba3ba061417b40e78756039c3e383bd07723e5a94ec5af235e454294dc9c11b7146be8d785f4a53311848a6444fa00a113a94bc04f03cd435e24c90d6a3e301bc2e9811923e14a562e9904ea527150c8b55291832612f2876c4a521d905be079816e96db126c248849716d923ee0d881a911f54a1e0d480f3250d4a3e074840ca51b128c327528ba5164a3449d82cf11c94a3616382c911e54a2e18c892105aa237a913c04f244d4a261c08fbea50f08e48a15169806e45a2942ce691d8e097c7a25281a5023dfa941c36d161d4a066d583bb1ead49fe344833aa4fb1374271856ca4f7037c0854ff58a863fd2722c3af1c8948ee6fe82631d21288691d8a209de309847124b698096012477849cb8a862c524e0c9c108ae118422e8b68938327044e38451139548469088acca4f3144c1ba5277837212f2931c4cd24ed48ee91d80fd138d05be931912502dd49de267856ca4eb06b4931912502c949ce29c83a2a4e3004400980b6a2c701741bc44418ba60db48b1844083ef42940fb526f839222a4902889a8a530b54294526d9faa17d2935c27d2181493608c85d308be0b3c926526981ea28e2933c50b0a4d499600f8378a4c706b419d526189b2137c2b64aef83621a1c22f87b3092a2bbc39586590f2a371a92fc0f3027914a62e9846103621a1c29487b2827b06a409e833aa4bb03d40d884990f6604f639687310d9a1b7409e454d822e17542a6525b858e0c6292cd16f0e51048e15482a70246418292bd25705592bbe16a91510b5e2bba36fc4990dbd495e0cc8300a42b071c0e482a6827b485409e47cba2de186c3e5863aa4ab12648a1d15b028e450a929c7310dba42ea928c50b0a45470e2b391c2a49f39742098e44a49b03e42d9854ca497112c223812506f10d5e1ab8353088d492681a82e49d1b098c74652479d6a0e04756516989e207420a1c0f90b66050a329c59b0b9517e673291691b0117d62fc86530be949161b68f86a48716b431d44a7894e1212920c5b30b5e2a0a91ac44d246a111a91fc0f913b9279e07c80f513cd43f6054811d823a43f236fc63b0dbe05a291ec5b5063143f61b685d721f9) (ReplayFast.packedGroup 6 0xbd4109821503c6075487886f10dda18cc35886a50642026404b854704fe06ac340906f18a60a2400441e3838208f411d84cb03c61a620f0c32f065a1ba43cb904526aa095c319832081b330e4601803f16f6107c64491a5188e2ed42c784ef069202940e08b7d064614d482286e90de21bb4810870d09961ac4352850303c246d4121800b01b20bd410681dd177e0eec8c680090a95078605281e123c62efa5dac26118052dee5bd83bb177d2dee601832f066233ac12b8b5d84d609845f0913d188d2cce8898254818f086c83040c1818206040634a938d0a1cb439787bf0f3e27e675b85f693ab028c84b91c0939343ac0a3908090ff21fc4b789d5045e23ac18a895903560c5c4e4868125ed2756112897c90ff08c44e248698d024a4a42ac4cd09b21732423c0b5107f167c7de42df85be488a40dc2e31033177c30847cb88e6101a3c8cf6f255d044e0ec81128e33135c26f825302451b96372831905ae28d2372c2cb059e29ba36ac81b103200a2353c5d322de1eec98245938b26496c4da459385920b544c24589827e13260d8913285b71a0c3438b5c85b3036c996411d8aa60472146ce891e62097c723428b882610ac6ea4241806e41148bb8094841f3d4c7b484211c61082e169920e83cf27341688b3283bf0b444e741db9f6e3e1a0b0c4dd09aa1492097d13b2406488a07fc331023e48ac06bc5df0551003601b81cd0de21ba481081c123c60bcc17a8213001a035c11f828d0516077c007883509e200dc0e686ed0d4a1bc4358886901fe024c0d5874d031e1a043c840ff812e0ef43e5868310a9035e4ea8a4b00120ef452081ad0f661a0c3d84009806e0734374902123c6084c29a84f10dda1a9438686f50de607047c5874d03561a0406b81e7001201347ed86e481af130c28382450f22035c0c7400d806e0734374902123c614d427886ed0d4a1bc40e08c770b1e003426581e303c2141c00780d313aa00dc0e686ed0d4a03fc31a916f0daa42ec52040ff89e22be43da8544801b00dc0e686ed0d4a31dc37486f10d621c3400691b5051a058407f88690c6a45bc36a90bb10a903fe4238095107e18d48b781b30e521eca028c32d06620c8c0528b7b03822fdc0ed825706360c746198bb518d2469c01b853503aa41dc37486f1042a4084386820f01fe31b4028812f189e09f45eb80d3236a0a340ef81d9001e058641a885510d2058419b863524b104be29a81d50dd2408410786ed0d4a1bbc38c86f10d621c3483b8213042a13c401b81f9025d014607f8c6d17ee2ed40ed825718d2075437484f1186614d401b91a7014a070419783311886468c13b904f18ba2f5c1a7858d084628f4028412f8a6a0bcc17a858f05120914006800701ae1a9c105812f035a06a416c412f812a06cc4fc40ff986631a429a8bb5234e2fdc0ed825703aa1ba4810820f0dda1a9437787190e1a029483b8213042a13c401b831d03822dec1918331065a09e4141827f18862f5c62782f305ea034c0fc8289048a13242c98699009a082c0b0812f01fd082e0c787310f22082c57c90e90a89082e341867f05b5076e0ed858917ee30cc5da8c69203a4084374820b03a9076e2c48bf7176a00dc0ed820b84be098412c8bd718da45d462741db841602945fb81c118662ed463491a703aa41dc37481db03be0764426869883b72fdc5da8c6903aa1ba46199077234e02940e0833110fe1a640ed8a2e84170ccc19880a517ee16240e0800d047e09045498c33176a31a410584f103aa1ba426581dd145d16265fb832f06620cb4621903b2346021c89e824f18ba00dc5eb8589084609ac8c587b6a09f033c19783312346093413b8c5d01aa2f5a7edc593209d3e9e1ea91ea970f13c45c391689f3f3e7c7328fa708423f6a7cfd24f085a105c7cf50fd8ab243f29aac5350a95467e0e180830d31013e0e0804e9f7f0f048cf4fb79f7e107c7db43fd81aa108c2c683fc87570adc11c85d50c3619fc2d783ab0f7617c21d5c7130e360eaa9a9c48b0f914d46037813a8efb177422347718efa1dc29a7ccbb1996098465b534d84f241229a5c50f06e94d2631d910122a905be163816ea68f1e5c3a6534589fa0d822e2c4f90b892fa664c842f17d14cf699d933ca6874d0c2158427082a318c2388c5ea687318420f8431191611c464a501f8586407a9a0c51f0cf5189e313862b09d1143628685e109d14cfe2188c94a67b2f942178c94a677109c21a8be28f0b0e4c3c2905ea6731a3c99bc5dd0c11042e00e810aa66b2eac2da81d4a66714d487751c9896a12c499942438b1e0984121505f89624cd21fbc4b1096616341fb449d896212cc2c6841b093a47241fb449d896218dc20d849c8f4f12c4259841f0b1a417c3d353358c6e127282fd05f07ed0e4e25a84b10a660e4a999c08507294cc60b1849e87f312c425980d507f14cbe1ca8785a0461e12996c59504894cae2998398a65317ac2d685c91fd94c9e2df85c123854c9619885df0cf5407e230901e8fb706bc03687daa6471a2497b507580c641d2744ce8904d6098470d5321a18a05ea0b6c1af01e6024c0b686d90db61b3435d8139031202fa923d24719f54c7e481806f12c541d628d83788f1f33ec6a88cc71a1a13d401b878f20ea411298ec07300e2237a98dc3831c393a266f882631d114c66889824e8f6f)))) (q (q (ReplayFast.packedGroup 6 0x3d407c89ee9dd7154c0104e898cea19ac304451d8bb614723ecceeb0fb24b3c74447b18d061ec419c4fdb80f2010c0734fbd80e2446a7dbcfef1a4616546ae4f9d90ce01c44044f9984c21eda7c8c42b082a3e72208c427084a10447d04f87839218bc1804f77835a06ac3fc4c27a3960cda010c689184d006601080189edf1a248a64f5f867e4ab27a2c0cb25593d060d9902b1c2f1aec39783369c230e047af43f58bae0fd26f5c68b253d379e2ef82aa9b9b154c96f4dbf9bce37347cc83b51b7d1dc61fa877126a5138625a84e091971a1480f48c7836249fa21fc68705aa4b1a1fac3f5087d17be34285ee905b37ac70882611c2d209616582d70631208e3d890f489cb1ad405f44e18ab246ca26dc68322b9134e34485768043008422b845110450086269802109b6232c230882289b71174010845b1059134e46384e509a6138426d845d104936d68a3912522a10a2e1458db5082a36fa60dcc1b1fa93cfe1c890369e7b177c3064169835a05240b44f378c321a0c31d4f2f8356450a6dbc5df22c1187630e915a980706c419b47af980636da2ddc7af0b7537662ef82a699af40849a343ff896612c41ff435189ee335a00cc351019600641a84dc59bb237147c883b51b6d3cb678f82611eed37161d683bb1b890d4e29983ad0a8d0d46269835109b60d4c8098db89e5313dc0e84f278cde199c3064eb783620b4493f45098a124a5a744ce6708423f72720c533009d376e14e81f49a3b1af406247db8d0a1f6a3acd0e10eb21e3236fc09321b10d5e07e85b50dbd00862ee83568033008400c80789a333f5c7d1841f1fd11be605a86f881cb336480280e50219345e2ef82a7217a048a64fc5a3080d15362d6845f0a99326e16b82d31355325e33d847d0e1d092612482ee992744345724c8999520eec5e2432387820c8a146ce89051931b616382b5148131a61678a3298bb166c2e64c539cce37dc1308e2092bb27cc4ae80fd1315313e345861081d32dec0749034988f3aa475d84211bed310e2cd840c987319d4335861090374aa49558eac8d271a4c40d42eb8bba17a41754c339c8e109c7204c038516373c20f8dda97ef1f0401c913697c3177c1564bd79c8610bc7d94bbf810a025a4d1c87f1345040620b8100976b4014824437d86fa0d8a5cbc5dd08952df627f85251ee518e683d863896f717a48e9428d851a3ac25aec4710b4d2b868d6901c947b095c0ea46138a7611dc1d2454587aa41d211ec23d07760ed479483a90a8a0f6430980c907e115161dd823d0a8a3c9c8488d1307063caa387c59f0819184e11e83bb0b0a3cba2a2c23d07763cbc02883bd1e5a0ed479483a907aa427c00d8061074211e425c81a48a47022c1ec83a089bf07ec8b444cb89b2134429144c588ee4b6a227c5850a5510f61c18f26847b0ea486283a9047a46ac711432397960f541b480110026305c1bc42f587aa0de211ec3a9047a0bce00a8362848709ac846423d85e6090c11e425589fa173211ec23d00ca0ea407591ab06c24d141b1843d1e79090e17a825507520ed412191ab1e710bd61d483bd06450bce12a83b5077a0bcc17a83a923560d841d48363183a3cf2191d1ab1e890bd679b82431e810bce12a83a9076a0ef4217841705e60bd412193451e750bd61d493451e8d0bce1d493451e7d09561d484d106c108f61d483b5077a08f2123c59b048711c4206423d86c244d41b184cf1a3a345c0098c1d23c234620f1c2572481078657080c0832f113c824412d8d1615ec9a040d9899e137c2e6400d8576448a004cbbf1872020c6018009006e003437886b1012a02e4199832d22fe325a006cc031936003405281a10346065c0ce8331065a03648b48c9f03f2325c1238c528013326c5df8c0309e219cc004800d065a0cbc0ae83210cda193c0968c930c6606840d18197033a0cc41de816321e22f8489e8c4704b245d46294009865a0034197815d064218cc3268c9b193e13b45df8009025a15143ce86f31806036606c81d4825b14d461c4009801a0cb4197815d0642193464f8c9b09da300c06c8bbf187214d431990f1012607845f08037208a1ba48108dbd028e029483b8213001201441e3848716fa0c8c89a8b970092471c3098689025907860048051039f0f1c86240d9801a0cbc1988b5c801b0034043c1970cda12f2006c00d188e06840d1866d032e06741988677065a0364139808681b30034623800900a20cbc198859d04aa00541e39014801b300c0528197033a06840d1800d04fa314c0fc82890506327c27a800900a2011412b831b039e1ba438691b501b649ec644400d977e2f840698c030076095c004805116fa02941918331065a0c7418d80d900862e5c0fd81cd0dd2408437a8c9b1872020c83b901d147a0854262800d0512452a06ccbbf18062f8401d825706660cb464d81d509e21bc437686b10d4a30e404180d907521d34387809681b3325c004805109f60da2004c0091935021e629860d057900261ac832f0662036464f8009188e469404390330b3a300c64483bb17c2093c210825719d5002661c853509de0d240528bbf077600e40418c03001205748c686ad0d624084378901d23c6078c822400998722efc601808300720eec29a80d9193e13bc1a48b7d014a068419781a30646065c0ce832d03c2408480e91e305e6) (q (ReplayFast.packedGroup 6 0x135417785df0d220fa493e9325097a182432385cc99270db46494e798e5e1e7c26982f88a4b425c03bc2f903b201dc43e85250fea39e41628893062a08c418183171076225c448889903561a040a3861b06ae225273cc07705f2076429281c721ae39e487882f903b220ec43e8027002e044444a80fd1c6943c617c87f501420c5418f889309b6226286bc58509aa435a292c07705f20764117889310fa0b1411788930466225c34483390e5e1e7c82d82f880ef07240e38dd900ee058611981611e8901de0e481c7002e007c03b92ad09aa376429250d789ba149a860c1c71dab3b546865097867e0b92849cb7b05d906760ce867a97c307240e38be08287117c0a14f91884e3e4279fc48f1e7d4236341916a89a715542694ee383664c8a4c6c0a3131934067718d009e5300fc7945081850643023e5c5a30f95129e31184a6a0f7176497d40b18032084417c80b082870b3c0a150698352435a0b7c1b102dd2bbe1678aeea09b0b1c92f503b8cfe48820e1c1c321253b8e0ff8ee2a06f10bc95d4fdb85864a62296c1ad0a5921860e481c7022e04644278b7b10c13e1e0d986b50d761c1c39787b90caa0cea7b7c027002e04427afc21104693a4644d8147107937f639883369b6b0d5c4514cd78c2a186430d926e919f1ca43838731065602840d987b911930a3c0c748c38d063f5487a87ec91430ab4427487b89aa1374826487987da0fac11a487580724632411c1c9038e208a424c14706ad208e1718dd88fab01e4781452589ba14923d9c1c71ebd1dc66fe825b1d211106051915c85f3208c1f687b310460fac3ea801f002e0be4823822508821ff440287eb0ff21fbc2a9867d83620b44010444189aa137429387d50882218c42e92e110a511063ea81c7255a0abc22088171052319440e4441855e1f540d784410136028c97588bf1142153c0104441835e01c42568441114222ac2a9906f0cfa4342220c1af018a1aec39782af101e49fc341831f11ad0be63d9822510461ecc1f587d508821a443d987d510460fac22084d509ba149c00b801f00f2403493284e70392071c43a8879090e12ac25088c90cde19d42ef82230136066c18082f906421dc495688c310f51dc62ef84e7004e428415785fd04fa1dc442487d90d02217c4519301103d232627384d520d2182243cc4bd032a21e49758c391d12231613f82e490eb177497c92350326128425e44418392071c2208b7b10e9110622088c9118a116c46748c988aa114446448c390be114443044419186218c42e886508822182461c4d509ba149c00b801f00f2071c95682af1186230440388d518ca22b2461c8c3100a22fc455807101461902461ca9311861ff44508c23836649fa461c44110023194453487b90c61fbc429880d1ede213a43cc1c9038e064c0ca910a90ef11848f8487589aa13742938017003e01e40e382ed255a218c3f78853101a2194427868908c24532439c2d300411dc63ff87eb1002114c3b842f990460fac1d488ab108a235c17c889c90e301e4436486f80e21902436c1c710d74ad466348499012230c4578867105e028c9874837833e088a411c7b3044e1ecc11487d507e1203e16893008fab02d42b592ea8ee320243fa87f710061ffc40085d70ee11ece3d987d507d621ca3f8c06d027d0be630d81470d0606b487a8735220a1ca4395871b0f2a0be46e58cd723c51f563d9823310463e1c43887d5106e1fc4049884910f61a0c40783070e6a21ba407c87b106e3e1c40748499f0e21c43ea8837035a0c3418e886f10d646dc840930a90471f5481b88368fab135400b87b307d61f54243836909c600941f383a310e6208c3f8801f038e16147ed88491e0601c41d883b71a6d208e11987b28fab0c2c437831f063621ec435861b1f0e21c4341908d0e561e54411863a8f671ecc3ea831f106d1f563d9831d10d61f5407e88748fab3e1c438886b035a21e4344908106761ca438d87b3061a21bc0a3886d05ee18543ea486d9f0e21c443581ad10f21a24840833b0e621b743d981c9038e42ec11c848710da1a343ea866f25220ab23eacf8710e221ac0d688790d12420419d87310dba42ec24387b30faa1a3432747b39f0e21ec81d88370f66203e435880f10ee0564190480f9f0e21c40a484931b6a203a3d9c87b207620dc611830710de203c7c38871035a1ecc39886dd028e41ea611d03b106e21ec3ea81c9055e0a14183886f028e03ac7c38871035a21d424c8c22a07740ec840831b10d542067c38871058e203a81dd03b0e561e5443d831b061621bc43c886b0c36009c00b81b710ea16d48a9909910ee121c0a9810f02f540ee7c388710f9a21e2411c5b510e91f5684090bd0faa0c6c41b47d5a10221ec2d48f8710e2208c43b87d5212d208e7c3887110f2420443d85a90d120564437861b2076208a3eac7d50e6643d285ec4e709aa173284bc4931e6d42367c3887122a2203a840d0810c9a192425e50819f0e06e411a507ba1ae21d27c3cf87060621bc18b8231062a08bc43d8879106e1fc430d8681028e06ac1ab8874827306bc03681388a4b1614292504f839238641308dee9f0f0c4443545f3835217cc85c415982b23e1a81dc49910e940de24b8874a02b43ac41d46418d0e457231fc6410ca218fa096c01902591dbe1b687570ede0f4c32f91ee9fdf) (ReplayFast.packedGroup 6 0x41e40b0881f102a20bc40e861b09321ec41f183691c11058617c81ad066e1ca438390790e5a1c5408b80f5052622e432f8e4b07d21ffa088c817107a03d4451406b829e17ac03b80a7067e0abc02781c9037a071c0b0811104fa38347078de91c0635d470081d509da163c01b821301061ba437786ed20421e4c352901d0b7231dc11f863503ba1f9440b883d0d32045c03585f283bb01dc05382af06721cb439886cd0dba42ec4058095022e04e2088c161004e071c00b8111110220e47068e0f1bd235d470081ad03aa0cdc37486ed0e62408435286dd203a31dc85d4161804e005c12b81110429053e0538077050e0c6c84b407780ee029c02781c9038e058484b8b7b029e39ec76d82011c1a097c444881103ba1aba173c58f1f31053e0e380a7009e01dc0b08027002e053c173810f1ae90b9e02781c7039236546c58077014e058484b8b7b01d6097c26e888903ba20420a7c077014e013c0b09097029e0b9c30184e709aa17345f081930c9a12f2173c04f004e005c119810f042908ce0e481c7046639f412f8edc846707240e3826b23ed08560e481c7243237a2100c027002e043a0a7c077014e013c0b09097038e07245bd8027002e222440881dd021e053a0eec04f014e071c30284571df5053e02780a700ee058417c833f11020abc40881b1066e1ca43839079110a1cb437d86cd038e072484b8b7b11121f845f081150bd6053c01b81d50dd21c34811839703ba0b6410091e70b1e209c22987b68403139c01381c71df23bdc2078471073a3c041de888283bb075437886b1006e0be40e481c7047a3b442928c290aaa392a0a7c0a7055e013c0e481bd038e39cc73a8de91cfa0804041803501a601ac0a791b482c317ac0e481c704ae1b5418d827d04fe204c41d86af09ba16ac73a8de903ba39f203bc0a7067e013c0b0807705de119c12b827d09b9058602780a7067e0bbc233825704fa1aba03bc07705f2013c05382af067e22b411987290e0e41e446083e9042a0582119c7cd066e23540d98233100d0776069858f09da03d42dd91b480ef029c19f804f038e01dc1738257063a09f413f88990d5e13742d58e7d0b5a225203bc07703b913760e481c71b1636546ba84dd1b351abe0e481c71cf63b6c7068f0709bb034c26e8f1a8a4b07240e384f103aa1ba4376870d0d4a1d347688ed71c0113762c789fc83bb077410ac0a7067e0be4108917e83bb007c0e3801703ba05843ea41dd803e005c438416183ba029c19f82f9042221e402784d5004a138c0e3801707460da40b083b507763ba20eec0a7067e0be41088235009e13540e3801707ca0da40b083bb1dd90586053833f055e0be43fd80a110dd01de11981c703922dec053833f055e013c17c82ef063a0c1c03b868706721cb439487bf0e0e41e41f488bb260a2072053c1c7014e05840ee40a7809e072400f81c7002e376410a80a70f6614940ff87df0d5e13723efc01f038e005c03c8d028f6708cc117889711260b1443e831b1cf24052292c04f05f208440e387f50f6608d4292807119cd1ece0e381c9009e39d4273802709aa005c188887d04b609746f48c2b1cf91abe02784e70392009c26a81c7002e16ac133826504b23b746158e028b5713c401b887d03aa0c7418d8311060e1bc437688991076224c44886b10d4a43d4394871b221216ac05c82331852150c44b45ab85f208443fa86af0469029e10a81c70392376402782f9042239dc7698d971dca13c405380b90b5621f40ea831b06221bb441d82350d4a1abe04986a78ade1d322d5c04f038e072476c8e7709ce009c26a801704be09847028c2b1dcd029e0e38d971da6020c73b80371dca072476c87e305f206f43fa8233045e1ecc44b88930d5a1ac435785550f9a40843788729203a0754383823b0432029c34e4215809e072426a81c7002e08542d58e771db23b4c6cb8ee5006e1a9c109c6ad0d62408437882128f67071c73b80371da6135400b86a798520ea41dd83691dbd16ae10a82b3057214a40e3887b1e8914a63f983110ff1137603c8cb8842b02e40eec01f002e01e40ee4213a03a08e40ea41dd838e435c956407785f222ac457889b102e22b445385550d0a12cc353404f8426435c03b82f903b208440e4801f038e137418e831b062208d406592ad1e064304436827d04fe020c7fd81dd11262dec170804e83bb0be48608215038e4ab413f827d03b214a4170801f09ba071c0e482f903b2430410a852916f6013e1bd90c10a6a0be40ee81c9116607ec0398e8f1d9a37ec75a87df105e20ac2c785ab01a6013a294c83b0f6a225a109d0d700ee0be40ec81c70a4a4ab43d990c1042a084c18e831b060e08cc15782f9065607240e388b716f60b8429488a7102e22bc4568e9119ae12cc08c88fb0cfe4a52294c2f923960cdc39886bd1f2a14a44048f9d06513e5617c87eb1a3f01c419445298d06203c4008529100d22de409889311321fd4341880e9167072468f8cfb1ade33846a384f10b1e034c1a5804e8dab07240e382e11bb1149600f8017046601e203bc01f09ba071c0e4852516f601dc19f90f105f2084411a837b25d2009c26a802509c6005c1f5858507ce0da41d18f0310da227c36a88b308ae36e244fc3bb076a3e52437c7fb113e21bc45b50f190f606e4119852500ee0cfc17c821109ce))) (q (q (ReplayFast.packedGroup 6 0x13d413085bc82ff1e840c0817f0edd08e62e98685204d08662c98b1513420b3c561421786c60d840089040841305241c883bf0eaa1d5c3bd83d10cb611b20e3c1af09c9070e256915e837b15ac1998846831f16d424c863a82df07fc9144165859e4a7207dc27f2699030e91d826b1de10136341849b012605ba00fd2032275005e29281210891003e02787ef002e212c1838851063620cc18e88670622214c87a87310dba013442c83e3001d005e00b83e7001d005e17c8211009e178400f8017109e08d4061886306060c54433855510a220cc340861b0472051c0d580fa82b309ac70c40fb85f2028419582f70e3e1c8c39087250e2a1c243dc80fb0316198414840fb91921992044c623240d005e00b804f05f2084443288230469007e00b804f0392071c157801f1bb2219200fc08905f2084411a85e1009e0c5c18a886310ce007c34081ab0ab6217a044c04f01120ac4429830310a103be2ee860c8113013c4274017809e005c167880c802f0be410890f7009e02240e480ef002e16bc2d880fb1b1a005c2d885af1d4207247438263209e071c73b808901de013c00783cb17563a640ac879720421bd480e82390a120f5474b41598a6a13542a583a907760d9474a40fb84c23c8c6ce8027847a4ccc8b4401781120be410881c91e4a3a8c12f8e39046a095c0138017062a0422077c1c91e123a041308f168113003c1f3808901870be410880c28113095c85e404d8356126c36f4025a6aa406c044400f804a003c18a801f809e20ca007c2f9003e1554007804d0ffa1fdc25a80a901de202434080fb0d020be42aa83350a5205643dd81650fea08e48ad87210e1241643f741658392071c5bd882310021fac40384590ba60b3c8fc41598392071c38d916f22b608e43fa8b7b104620042e9880681f7051c17c80a9096a07240e38f770ff20cf43988729182a1c1c8b781150432174414782ad0fe903be17c8555062e1ed43fc404d85f2007c2b78211009a030e18b8234809b007c0078025062206ac02788511096219c0a3861b0d020d5c42f4025803e0be42b78f5e801f057400f800f01860c0c186804d004a22bc3448fd50e621b7429688cc81870c34404400f801e030c18387f28187003c319815d009b0c0c18386271109003e00f868102b20bc417c855506560c0c7bb800f0ffa200c3fc84b50152052430c84930a020cf43ac85410e621ca4393875d0e0e1b9c82e8ae5042e1414026400f82b2003c24988a925c222f2007c68102b20bc400788a919ae05246da404d8b22070a007c2f901421a042aa81bd25ce2aec7ea853f011e024439887290dba1af43ae870701de0ca483e8219009236f4381800f069647043f3402582b20c34469401f804a0be4108801f016e16e42dd927d117e17cc02682f904220c4411a404d91ae201442281ab096a0be405087e90656139c013802509c62234283832d03761a5c181889d0c36051c0268093116a030c468815b0c62069433d81150ba2063c27087230cfe44fc46a9325112d030e25091be809b051c0d584b505f2028419581bd0186448435a86b70e0e1c6c3ab86d7042e41e48ad911521b20594104804d0476124c24d80fb0d3a1d3c0444507911a235c402884503560be42ac84b50fd20cac19088ab02b21a0c46188d1159e1cc4394872b0c32124c04780910dba1c9c3ae87070f2a1b9c31d863d01de372c5748ae520f2141c2c58e408be716ec2dc831d062e2234455880505f220a41638c270e621af403783288b7716e42dd804f061a1784419885d10a206ac25a81470be6024c1f588588be70be4050832b2242218440645bb8b76178602787ee8b7716e431a85bb060e0be419581c9038e013c2f985e110a220cc42e81b30d06230c0a3861b096a15643988729182a1b9c08a85d1119e228231ac3110b7716ec027884a8c4f0be42ac84b5107206ac447832b0642220417881590d0643d444587310e521cac30c84930a021c9c3ae87070dce1e5431d84ed15d22b9410b85050b16070a2ddc4e709aa17340e48f6f0b0a3a2a2dcc4d5004a138c00b831f06360c5485e85b9074616ec3fd87f306d2189c0bc80e68c4f0724146835b0ffd16ee18a85bb0be7013c42945bb863e16ec2f0c04f10cd16ee17c8683159e3f54398872b0eba1e542dd804f10b916ee18582f9222a013c4288859076a0ecc84645b985f20fac414880511ae223445580a10d060b1c037915c8acb155401044a98952054c2b245ab89f21732030c06120c9163e04990568acb06d40bd455b8c362122292c44722761784128451f8d02150c8a24513832e41d4911413d837e04f2272c0a3023201bc3b784e48a1b06bc037904b25bd13a6288852689bb144c97840198032189a207c0190a19053600c814c873b006428f424b80324c2211fc019264d08ce00c91c2842b0064125421380321592100c0190ab5077600c907282c30064831414f8032401a014c0190051029e00c84e880ef485c880863e809f029c03b8287009e09fc84b404f80ee0a1c053833f009e0bb2088d253067101ae01d82e6809f01dc053804f09aa071c00b814f00d603ac1198111110e40347048efc82230cfc15782f9063a0c1c08881611016045c0d883370e5a1ca438a8707052641e432f884307d2392c3f6416181d60be426a81c7002e06b419b87290e0e) (ReplayFast.packedGroup 6 0x258a3aac25324c24732070c0e1245519b633b866d0c211d3e7c082611e41139e3a784e7086a1d52582c6910d1a172240cc69110312be622e845112e12ba617782e515b71a4455dc5df0c11292e372896a94932594158896893fb19dc336860a93e739fc74242c185ae0b024cece351d3e097c79046e7859631b236fc6df0dce0ed41dd8e3a8a3b07b428e48ff91fe26721cfc539073d279e32285cc933b26141688ac2933714e41d242b38566266a4c9c825056a29224bcc2cb058a0acc4c8495d847e3a224a8cac713120b4451c48ff85960b144d048d78b9a14ee93085968a7314e429d440388062e5a46ac58b23ae4c92469c0f3027d233e2388408901b101440688cf11a30b5492d48cf98d22982466c6451165232632188b291874c943b041398d9a04e2460c2c50596268a160c2c1130122fe5d983bb18ad22d601f88b4917b196c88248bb87aa305c8f448af85a20ae44ce462ba4e60e8c1d0862b0c791ece85087d88c2749cc309867a842b1ecc415420b8bbe08520f3c1e712e622bc52f41e78416079a45cc4d7099e149a0efc1df166d22de7d28e63086e3fb240fc039103d22d601b803b1af522ce33786670c1121b620c8fdc90cb21b44328af3057e268a355c6ab259122be16a8a8c915b169c00f48ab8d061102454cf0b04be3852453ceb91e72097c728454d8cfe153234ec42f0d39040e01a8102914713c49aa451f891e147a450c6892191227601c8ada909f169442743c588e20f1426783a500461344206483b83ae20ea44dc1ab183518e634086388a9b0b0c2a648998196211221fc45f087d225e19691d0912b17a49044215a42a0852449c2d712751fe621287f88ccb224c3328c3291273e8c7d484351c7d219e4338e29082e3d42400c3ef001e20023fcc42b0ff1219e209842d1c5d1aae35588669123296c1b68a56911f1fbc1904755883a1d547d0488d85aa275a445c39f0742135c444c01b20c1221e5408a5905aa25ba442c67f2691220e15282ab0392178a440c2cf165121f616482c7138d21ee1c18f4c90e33d4c69683811eb921be2cf844a90db40a44b7486793420ae44c9486585a20ae44ca48619a4a0eec699482b905626aa3d9c7b312ed217e33f85af0be121765618ad11e7e2b2a400c201100111661da845890b3214c66083ad1991214e1dd83af1aa51d3e856874f216e139a428c5dd189d213e17e824e909702341d048499ffa4182423c2fd04e64732083c597225d041616282d3063100a60828107005121166b08efb03f63b0a421c11902821dbc36443398d0e0ce20fec0a5108607f40fc8b84908702945c681fb17e920f60eb81f1107702948524833a3b220ca096c3310bbe04b48dc907b0c8a170410087b6907313743f34833a406455c1ba401f803e2dea417c1fb1de920ae53182bf15f120a60ec90788e6b1a1c39a48239e26058c709481f807a35ca202c825080a0b1416689a8880b0c6416b82d313050436202810c80eb00c403a4249855609241564129853e04a240ec2d705a2282240bc3a92355205634786090cee1a3c30493390cde4bca409d07506ea47648ab481196f641d489d480d92c625a416489749017133c1b048098bba04a2403c38507063e3238ac541051a0e1425f4135826a1c52402c06f11ed200e0798318900314f405347ff8d0a17da3fec9e712a203f44bc472389e613dc9528ece8c5313e432292ec86030c0431487228ff71f6443f47f98cca39aa3fbce1d051a0e0425f466b8cea19ac30647f58a1e17923f9c24b0c111fbe31792048fdb167c85047eb93e625744e247e9976a40d23f3c06106f51f967fe81ee8c97191c32547e388fe101a3f0c66f05fa0aa2131cea31d0e098c6f747df85560ab413982ee8c7f3a8431f8e368fab177c1708dea8f6f1a2c99247b38576292a3b0d0a503e91d6614e867a802f414400b47558866139a3a7c4e7086e42b2104c4910411150662985411d1a3b12392c92111be0aec48e47238c5a029a390cf931fd504d66d98cb5026a330a38fc59f06e1192e325867a8e2b36cc65e46e79c8a394a36fcd7b1b0e0eb46be46d58daa10cc21a8f5a8dab3d5421b8f7c8d5f10c4719469d886e10d47d14665885a10bc2148fae8cc313741bc45e38bce178c053453b8a7619ea31fc25f1e4518f62fe86030cf518d6125860a8c4f177c30545f38a32376a2f0c66f0cce182a2dec4fd18b916ee2dd85bd11be03f446c45bd81ea03e447c45bb91d6249c07988fe82c3058432745b984ca09a476245b1960a07322c9c4f109ea39c22c8c037177d05f6299817c84a3444c128457d8afa499a2c5c53b074d156e969833a8ab314a44c640198032121222cc08508b11506629826b04be3d0a29fcd8d1d3a058c6f7452d84be099478f4529857207647c345258d1a128c25e4443888611cc23a867b00c24752284c68d095612f2271c49909c5141e27b922c8a0b02c411145018046043a273c4e70a02397c2188e3c8a03106420d8e4689cf396473544e58146154c83744e38cfe490a270c1ad261614b226ac24b0c1911b603083788007002c001809682bf1a4499b410381a2057c081445983aa00dc8ca43bf89b213442934391867e0bb21b7c4d90b950d961e3837c8697037486d42f991c20ac44724291a0461d841b7410980820422147c301064108ee30284668303)) (q (ReplayFast.packedGroup 6 0x34866e2885902661b7a65dccbb047a34822c5c0890b16193a173c2e700a1219e56f8ae30a862b4a32cc6590be1083e433820e974713c4877916885cf0b9c21583851745190e2d586432059392e27d83ed06c11376346927686f713741bd4d37882a34e25c5c4cb225d201e75288071715106643681ff0831216642c8d369aeb07fc69f48a586ee22941ba4d138d4a4d52061c0c31e963b3c12f8e708e471c8c7574cf1a4c6499a521ca2914ca290c87e8a68811b02341d14cb99aea3de21b7c4cd06dd1d6610e875897ff097c11e42e780a200245ff838505cd2e2e68d8ea51a2633c4130837f2511212e449924704ce32e223cc47910950b9e5c58ba305ce2e12722c4c7044631b493c4d159a2a36ec6f183b71bb9345668a8fb107723fc268ac3bd07763eaa678cd1519e1352e838852a9a2b34541308d4a9c833bfc43583bd1e0538fe73683bb1b0934de6a08d37076a32fa00bd13b002d0cbe0d881b311d5094619782509c7b024c4a94de1a39625526e8c4131be902fe0d780be905f20bc18c4d759aea359a4dac083010a3c6228ec5690a39082e170820a908f199c42341c788ae071a086c1550219100e34889b4824304842014863801e0fbc431484388ae210a11cc4b30471009e27880268c5319243144d838c664ca2423c671108d006600c84d108151fc616b87f08847360c6f084231ba10836041918d213a08322d8c0370b6138ee00991029c733ffc7ad4d598b4e101c2068b7b0436038a0cec56b016a0672436c86d1ab138be15382a51a9b19a4948482f93da0b544a940e181c2093202ac0431d723534417805482731a2419d880f0e5a062409c4c15982a3b0420b8dfe9c3b163c3984e19897e4c6c2a04e15996e32d41358cca8a2b173c37c851496af12345ab47699cc23fa42118fd680331da40a980189c230bec190405382ea05c4029432f865e093202cc05923a9383668d8f2b07023cca0adc15b20c120ce5bd88329a27350c1308d129c13359420f8d5693a327440498a289c0b101c3ec488f911e12ba701c9e30126244a3f9c6910fe50066205876909b200624adc27d00f90176198837510664bcc8ec837709b201746e5443d870a10f222ac46108aa256a700c46108aa23b20cecdcb033a06926f5cd6f03f63c1228ad20303de145402d83e09bd317548d44ddba4ee0fc21ecd1bd07b1068e3e581a3107211d49514501802614026a6cd4d03f63bca16ec4f505ba41126e5c1a505fe27ca6d6c623193d361e54988c68833361c20c8dac9b7b093498c824f01c20f7c9304db594e64b844864db38b3e102a68ccd190932125c5384d1993ca12544ec4411882234626d6d3171d61289e24a84970912289a6c3cec91d7a3aaa436d2b71a72106c6a14411882221b42188d8690db10444368fa89b53365493f4d199a323e447d784131fbd36760a984809b373ac46a181fb1ddd106621884191d81365e04980c09b2b42d42b94d8d819608d26c5c09303c1361e20d8f9a9afb0b4c4af4d7ba11235041de8cbe9aeb07fc7634cb99ade4af47d941a38336068c41c4bb193ae024c4834a4b94e2276424c8a66949317b46f2414ba07a052a4ddc0dd239926d62ee8610934b271c4d182c913110be617c8724906f20dc6f3499789ae2ec24bfcdd7198e0e146dd4967940a2c942498b2a91273d5c7088d3090f7224c524487188ba116c4da47358e6a259a437c87b10e102de00e80b701c121962ed8cb887b30f640d2486180de25a2372c3bb1a791b5666e84371ac91abe36a8e290d5e38e2336c86119790b0643782c107720eec7bd42c19b5a0edc6d442b78dca292c4c282cd13690ace15b82b3058115666bd8d750d1e161430885dd1872426c992866d046208a41f7886507ce4bcc6dc845d15f21144476897f134a265c2ac89ba9aeb16146b9823104520af40978d75253535ee2c28d739ae63dca6bac3e719ad35ce7ab83851a6121be7ac8f55077a368a3fac22920c1103e3fa80a7081e21ba681cd3504d6334a443c88725ae268c16b8b28989f167c20345c58b2e1712449cc4f05a2224a627c8e505a623ca615cf1d1d2a09847ad487b985621ec69242b7856e0b024bcd13b12f11b9e15f86e722f5056e00e815a915f13f461091be90570a0c627902c842b20ac457821490ff21fc22e8d7290ff340c43f4d7388b625d26a9c83b1091335e83a8cd69a0711845404ce78ad6074c37c40b381662b0266bd22306ea476428b82aa98db15ac6364cb98bba0dea4b2cf7312ca3b0a636c0b50445292646d891305aa241a0adc01b02b63ff2085c0110215178e2f182a69327048c6ef4981885610b471c4979a41a11324b2c1ff1ac10ade4bc8975056e25924bcc2cf13251b9e3738a48857f25e415f89830572260215fc2d1057e2ada634ce0503f6334a62ed2b31d45314e7fe8ac0989f166432185aa9867131c81a85cf088e112428c920c98570e141bf8d268bcb04bc0f7920303e204942f24c1b9a5e18dc6994c1789f62ad24f9c0e104a50ace41282cd056520b641689f304be09ac78641dd8bbe07725dfc6030b2e2efa3fcc7f90cc9077610981dc8907120c1564c15882a10bc6fa41dd8a3a07725f0c0fd01f2255a5dfc6310c792ed614b82fb03492e3645a9044945f0abc6f3886492c70cc407091408b8f13342e342c186320b0418c8a2f0586) (ReplayFast.packedGroup 6 0x1f1c76747cf8786032c81f88ba8b07160c30384ca8e830a6c3f246c58f421c1c38987dc8cb3051c08883bd24e91636328865889df1a6c44e8f2f18510ff685591b8878b007400a9046869f034c1de803b069e0c8c7e08fb904870f1461040d381a6364209bc4f1230a1daa069c3a901a643146c240d380760c8c6e183a9226a331c025934506fa0d8c1b08de51ba6004c00a84cf09a20f1413583a3214237741e5843b1e361ba437787410f260dcc26187ce80eb202c1d1403b826e0eb41da8dbb00ea06fc27885330076073c6c2403b8752375c01d8c131bc900ee1358f1b00761ba43788dd320461b1489a8cc70fae002c0698d9f0b4e11941cd83cb0706085c6e14075826e0ec41da8ddc800f45cc0038074837f04dc1da8d90826f06fc6e4889f07524d147e9860f1ec63f242f683a9226a354409b90c5138e39420dfcdc9077a3f349358fc91b92227c1d483bd1f9a394475c84f1226a354401a813318263f4c217826b10422624121800b000e09cc0df434f87520df20dfceb9037e394479c88a701a6443a080cbad07f900ee37787930de200ec135858d02023aaa0e2c34f038905f6278817c86a713bc1a94ce783623a425d3c0b519cd19ce3398dca90572e9c41542518d1a37e2063c67504a1016e02d80c6908f19cc42341dd866207726acc3311ab10f661e183d8945f28bc4434dff9fca38226e5c5a51b9520ae415912a9bf3188c94647f3972e04942ee877d2496427c97a88550fe537d602290089bab06a40d581ad11c9108e2118df50b2610746ea4df5883610d46bf4d898836336a3eacdf90faa37fc20e8ec08fab106c21a8df48d8310347b4410397ea4ac43ea86aa81a30344360810296b73624344868316b536265898681162d33961358fb2987340dc3b44c11a13630e429e45939cce164c72383851dd12e8e1ea91e88b2737fc60883c11caa0f1c7358e711b122e8c2c9817c982346ac7374ba39cde424467284fb1dda07ec2748e0e82fb0ed4042916902fa14cc1da8c1109262e8a776c5851cdd3ba68488ce49dcf096402f4e4f876a393a772c3c1235539162638c6d25ca39120e2c1c5232d38e62669060883f107c71c8f7c883f3b947b5841f1ea93b967ff841b1ea1223644689e29dbf1a3c3064edda36232a2505ca0b15a20c7c4f64a0b863a0c6c1888a0a9d33117492e4e1f88ca169a623c1b91d3249da20bc417188d386e20b826504b2386c2098e1e9db3121c79b8a869a2334d41308d109daf3b5c91f89d29daf03cc9344869892a21a273ac66f0cd220ec73a42518cd20a641284eab8b1a449a297c68705a614ba749c07303621a249698e90891b04640d4848d1d5603d48664e278f3e0fa44508a0c9187426c61c88c29b43136426b8509097a1284318405780ae010c8234d2387da4d12353c5590a5511a606592dc80bf3a4c02f8edd08d207ec8488d2288d33b6479884691a460e147a14469819611a4378873d1d263b6479886a70752141c7a1842d1dae4bf471346a79d263d2c27886a70172368411e8f8b1e191a9e76c8f310d4e3cd41bf8f428d4f11a437490231b423a4c76c8f31007e1bc435886ed0d4a3d2c2788bef1e7608f41ea8f0d0d4e0fc276ccda11db23d2c11e8e9309e211a437686a50dd2408c1e083c71e763d1c04290011822124c9954ed9a3563d22234ce931b4245a47a5405f9e9611a4691805f1b4111a6234822700f5017e7a4823d00bd11a67a48da108d2348c02f823d1e95017e2888ed903e22b0476f805f01ae113a76cce931e9600c476c8f0d0e06408404186b10dd2025c03891689dbf3b7c19f917e9dbf089c9018f3507063d0a76cc2111db13b6e28790129db3478c7864ed79e6a0dfc7a491831e613b4e6b78fb3070a3fb2768cffd26293b3e4cd80230e1d26961f78b4683c307846114881a446480c0cb487d934a3b3c43e88809d9f0c6416a8ac69d9309ec6684e05a46a3812763c06f12113af64d78b4912823a045864ebb89f613a25a6c4b309622d3240fc81f06b93abe1e090c48bc317843274c11806e30448f247afa31a44649aa428b85161eba242c44d089219a433784850e1d3a9e850841095772aec1724dd1866245e417446c789a213343634417882e10b46e844179d4e105c6f84eab8292433a404d32510113a76609931102bd36c66a4885907060e147c283b51b613a66239883e9d2f2a4c6114e9185a20cea746c11908ae4522743c11908ae4afa742c2e3025d361e16a8d869d0306bc03784610d0e0b5473fd30722b939f6051902b0ede1ad25fac8ff14aa25ac1638a348b8b40b42e248b58cd6494240fc8b5103d187630e90f489a747742694bb380a22ecc5fa92a7186139ee22b90ae9b830eec1d68dc08b03143c17a42478c0e160429540e381c6091a73cc4a521a139de33d8299263101e600a801d00f1351e1c28d46944b115c5124d4786fe351a73ac29d03e1059e0d5809302cd394e7298cfa9b9f0fb4113839104e6007c6e78227072209cc1f488332535373e113839104e6095c06680c901720fa41b1836106fa004400984cd099e134483083a316f627041b88dcf1fd539ce7e283831add20ce90188329cdb155493641f78cf60a740fb4e5f969211844d74e59891e2db450e49c7885e271a6e7cdcf1d7611647e347819a1a33ec6a88ce10f0235ba729c3831d69))))) (q (q (q (ReplayFast.packedGroup 6 0x282c74088f8827b14fc8798535104503f60448d4e812f12ac346864f109e0c7c03e8e8a811312ac18b868d07da134427d84fd215628bc1f5831d0112025c057c60905d1025e18e864f0c4a093c2f09003046a084474589f2811313f418e84fb145e0d7c3b49091055e12ac34683eb237642ac04484d1099e13ac266831f062e0fb411a80970d8e07ac1f180af1d162b1c56b892725c22b7a057c3791d1602bc07e8071124223e44958925035a3baa07ec9bb101502be51b8a3314764b84481409787da0c5c255868d07d608d410891bb01120ea4319822318da14140ca80af074e033c6ac8ffb012e271c4358f031daa3ef43c040979ff61f54211880b0836025c20e84351fc5025e4da8eff03a21bc43588099012e03f4034884d0279106e2c98e5b083639a2405d0870b26362466f476989fa0c7427d8a2f0d1a12ac2f0864f0c4a42ac18b850903260aa480283e30a26270427f887d10161da42c9841b1cad28be18f89fd863a01f24f9ce9f1e2a3dfc83b8daa938f29fc6da8a58937748d441c47d7a5c228da001c0030fad1d0600187409043000c41048bb800622ea4cdc003188d014e0018052890b000c24248c38006230a4c8c0031da1252e0018ece8b8b000c2e248d7800639da1bdc00306f522fe0018bb481c7000c07141f7800607da321c0030c851d66001875881c3000c07048498006212244bc0031a950676001819c82b7000c0ad41a38006068a43cc0031b6521d60018dbc87b3000c1ec483f800626ea207c003081d20e60018c4e8fdb000c6a947e780062efa3f2c0030fd91dbe00189f28ec3000c4cd4177800605da1b8c00306e114e600185388c27000c309439f80060e7a29dc0030a7518ae001862a8eb7000c41f4755800620e2325c0030c9518a600186288e9b000c3f346618006198238fc0030ec118f6001863c8887000c221470f80063ff2236c00308d9018600180608deb000c98c46ed8006325a33dc0030e1d19de0018b328b63000c88b459f80064a8a2cbc0032399155e001859e8a97000c2cb453780064bca056c003015913de00191de8993000c84541578006055a261c00320e11306001902c8737000c33d41a5800606921a4c21d25950cce001871e80eb10cc03a4331a1420cb600192610b3d0b9e12c82651c45043601191310b9604341d3428984ce164a05bc0030eaa008c05b42758aa6434c3b7875b0f421dcc91c8574848b06bc87d400d836200320fec9a100da29520f2c34505dd07360d689a0834305740d089af17c226120d0c0f301ea2b4a0b5c00311ad041e215842d0b2503c60018bbf0b9102f62c28eba814b000c0834087a1ca1ba203ac4310b25014610e8ac0809301148084043806e13c43d74027835e432c8a4400b961a2cac2a18b268013252c4a485431281000e00180270012021c00580270012309462a400b982627f2004c051001600240018027230e2e6a005c00904ea000c9a283a9006202940fd80031aaa009c5f38c4d178a097c0e686f10d62002c6518163231a30f2005cc130005002600480271959002602880430012009c848800b173600c46548edd03a2010c00183630dda1a9401380030752152c31b83c7194500ae2648826801300240154043804e2f4a015c02719510026004856f0006010c015801307d60f9c0288049017a01d400140bd801613c40e886ed0d4a1d34013803a80a3009c6044049804e30f2005c027014a07ec5cd400980120fb4647400980a2095c00a800306c2134401381a10cee00248bc8897138211342258217179610341e58465178a000c0228043005602940e080bd039a2e145e78c0d17f601245f9800a817b000c1b084eb0056009c64086ed0d4a1bc435886e9204602145f7839b0a6e3102028c027065a3742013d1931c96000a005c34d010a3922003cdd511f63782001c003000e42445cd400780062f140288003233202940248033069230240fd8007017a479461e8c8919521ba437886ed01060d44810919f0d621a9404c80f1138d001e05281fb19123e2c61e400380a20b9c27b803f000e161443c833303fa074437686a50de21cf435886e920421f947e580eb02d60eec3e0800b00062e2443a8c290356271a001c05109ee00fc0e886f10e7a1f041dd86ed0d4a1ac4374870d0dea40840018c31117e02f44e3400b877613dc01f81d10de21ac4617802710ea06ac6144003814a0124198832d04b20a248a581e50982130c2ab8b87048a002c00185b100de1ed44c8416b80a205ac5bf49c787761d348f1901d10ea4d5424c868121723f3c82d402789ee00fc0e886f10e7a1f041dd86b10dd240846178027203a495443a433386660cb46c64879866209f484b47e580a205ac5cf42e7a30201445c2816b870a0022003c7e523020cc4196800702d607f2003c00706620cb40b5d09705da09cc2f582e70011001e3f28723065a0ccc2c28235017246040b580510662001c45f83bb10f21aaa3f2c32d0666161411a80b92302014405281d7034208ec0fe88bf001228bc3f28385170522fe02888bf1765001e62b8cb1181a2e7c5f58269086e04c400347178e2e314a4c9c511132522ee8ef8610914f01c403988e6913f0fbc4b9482187de14ac6e747cb8f961f62405cc39206e10d420e8fdc8d3b199434e87f908663fa23f2c051085a00223ebc4710786) (q (ReplayFast.packedGroup 6 0x408c3cb87530de61acc1da853309da198c0c1818d0cae053c1b283738b2245a4837854686cb4c44605414f876a12d41cb87510f12417c35083f7191a301c25a83970ea61bcc35983b5006e3c6c0ea8b7917ca095c0ae8df4810f0e5407f84b5084e021c1b9933d18c643141e08c07082a31fa043c427072a03fc1b2814f010e073c06f863518b611c41e18b01119e1f1c2d184b70b6118d625a8bf9082b0e5c3a986f309da4cd2043c14f010e10bc5ec931117d1021e25a8c61078e43141218c0517c631f40438f1a829f198c25a8183031a195c01c842b082a0f0c63e83972312053c3a9906f0de63ca46024415885610dc5f180df06b213b425a84b7082a2eac63e84710f8e19ea20ac4b50c6616d40bc84af180a4d0c0ea808718f90d961b28415007210ac64583bb0f4d0d961e390c506fa0d942178c8a882b318420a8c5e8c2312d4259922689e712d460381d50dd2408c1cb8c7f1dca32921b2cbe506ca2f7a213c0ff072a109c218863709da12d499d8c61218a0f045d58c7c872b0e5464e4241810a12d425883b3265e09021cac4f318d618d43088ba119563efc27d8395190918462798c6b0c6a18441c18c788c6b03fc217842717da073c653461189e631ac191861119090e5604284f318d612d4258919d07520f1c1ca8ca70ea21e241208d4f17d9184604284f318d612d42588cab09f618441ca87510f12353c5f682411842329a308c817195513ce07f84f3193a10ac0ef8cab190a167e1bf8c791f4e0e145d0453f877a417a26fcbfd180e090c6004405896a2ce21b9c42b267d0d4e1bf8bc0848312c41d9933083bf0ebc8e4904319e50716379878a837f1a4407740ff81fe32ca0a7c39720360d4a07fcc0f01fe053c6378385194105ce1d68392829f2f3465784fb029e3b94643414f81fe12d41cb87530b0a13a437984df185903fe8488ba4812b1d0c1b9404f8cc6195c04a804f1625035e037824521f204ea04ac4b500ff0f9c585404f809e12d41f48b0a809f060c0c6893520de2952025c0cb009608bc18d82be809708bc1f6831b080a177c11381df036a0fbc157804b0e2e264c1df91fe8097032418d88ff061610142ef822703be06d415780ff0e32012c4249061024605cc7b2801123fe3c44073404b836a0c2c18d840503be089c90180b902ba0abc26c876f01ae013c0258cfb198e35b468684f101060902025c2af03fe402c7418ecb1d1e364475a8083037e0ef404a804b19721ab40e282431d7d013e02780b902ba206c68a8179008e053c03f824103fe3b2c6c883bb1d59090667d8cbb198e096412041df87da0abc18f853f07de06d40ef8de7033e376418d830b077e1dba0efc2af03be4b1229fc2af2559077e1f781e72562150c64d81de8a5f0fbc57a83ef05a20ae44cc452da2da087426143dfa3e63ac21bac59f10720f7c1f885610cf24804204415186ee0dd429b81512109147e6e28dbf076a0eec20a8f8e894f06cc818441782f2457a078c0d901e1083e10784171c3609642968e2086730ce40d980210e5a197c3df885e884736e46a38f89070634fa1bbc06106ed0d7e24a8ff482cf25f40b3835f02ce28ac4608311152d0d7e55082d114550b7e0c4824482cf0b7c5508167062e2aca0b3c2df1542059c04b891b014625f4122835f07d62abc340906c86bf025c1e5823107e1059e554816707c62a920b3c09712360b7c550897d00de0f9c557816706be2aca0b3d1bf090e06ec4be809712360c4c18f8525152e27ac55680f31b2e052435b86d702cd0d7e04b891b12fa01bc2a1835f13d610766cb86bd0f5615ca1afc2df062a2a8216fc097123625f40d782df066e1cc439586bd0f2a1a44037902b01822aa41f18aa5012627ac18f8e7907ce2acc556851f155d0bde1df85d91dbd0b7e558897d08c2025c48d806f06be2aa405182f7048a1ae436687730df61efc7ed9231153a2aac51582d70fe2081c10285f504d6075c16f8a96883706cc29742f786be2ac45508687012e246c55480a305ee45740388a2a86f3018484f435f95620d7c230897c86bf0d7c1f38aae86bf0d7c550831106be2a84515856f0a562ac454b82cd067e3dca1afc09712362ac474b82f785a628aa04bc3ef012e0bdc113897d155e0b44463872f0f3e22841f48aa885ef089c51542e98aa62a6215dc2050563075c3ef426384c62654158898884c70b1c15d8ab884bf0e6c311839e849f1a044fa41dd80e60b2c4694097845e089c55040898d1a025c04483eb03ba2e2c2fd850b03ef19141cd41dd8b8614aa044c31d049e02240ee83ed001e1a3430883c11822092a0eec097061a093c044900d002a336400885bf07da003c25583170d1a17f425e83e3078206440c984a718862e5c45282e503ba0ab4322928f03ed093e04b80890d1a093c2a585ca849f025c044865307c64a8433a844707d60c5c1b789c108ce20345be41d183a232da04bc31d012d056613181590b26058612f805e82b309840ac40af89e202ba04bc08907da003c25583170d1a025c80680150c9e46ec0b086250b2e0fac284819322ae07b411a41d182c633e209ec14705ed03f6512895e815f13b47514097812e425c25590ab22c2113a04bc4ab0d1a193c31090ab01120fb418f8317075218cc04b80fd015e003c31a9003063207446d5813d1ef6058c71b41d192a6) (ReplayFast.packedGroup 6 0x2f420b9c0090216036c0e2803d096231fc5ee81630866127c3c4873b0f823212004c009020331f401e81c5075e32740c08c048013040425184a1090e07140048173085a00f40e283af01b60e520b9c03d038a0ebc01c80870b52198c32e84b502e62ce45a5863907ce2d1a004c1010946128424381c5007a021c2d4865d096a060c0c68657031632141dd8b3916960f9c1f4863b00121f4c1c28d1c8203071401e810102f60bc617884b116890bc625a84b106c9040601e81c500720bc40c583af0201062e06d81c503162f72178c0870cc612d42588183031a195c0ae864d095e0f8c1f683eb128e2d948378a7484f7198c3da420d8a6a08320efc33d0e621af4122418b885a31f20bdc3af07763212085c1c5007a0ebc1dc8c7e81b712d4258817b07c60fb406d84a1095a26f44a38b61021601bc22e90b11731036e0bd80db038a0d641e4417b81b6071401e808702f60ebc1dc908118fd05ee075817b010e420406d81df21da06dc33384bc82f712d425881830316063459e89b102f60fa406b894283bf45c404340db810e0a0c03e808701b62c14868414f888e353422440db84f6021c5bb82f107ae0c3c04384b70a9600f40a78c8b180a312406d876b19321bcc51e81de829f00f40e283bb096e0f0c04381090826053c23b84a30b8a3242187c08705e20f5c4158caa85e3021c5bb830f07860bc43be912a861f0f0c17ac479098a12e425b806180c21982178c1c5096a12cc5af835b167509ee1788087038a0d64819827b0b3a00140e48ec90022010417a85df061e1734312868b0f6e14e41eb820125aa084c2b6921e861f021c27c8caa85eb09ec2ce912f06de0bd490f42f1810e071401e83bb20660bc413d859d00720d4c0ae8ae1061e16ac61f4353810e09ec03e417582ea06920efc3c30b5644bc7cb8642838b00f40e281df06a60ea41e08392872b2fb40c08bd08483301c1208bfc8727320c655818118150d4e04393450389077e04381c509fa077c1e0836083bf07148c1808709fa355401e8ffb03be304c2c284e906a62f745c98c7f17fa307c1de816303f645a437886b1231a30da1a9c3b503022f446038241085230120efc0871aaa077c6098ca683bf2fb46428241085232720e2c03d18ce31ac2c2808709f2149c2c2808709f213a460c852b0a1e316430887450de6021c3028c5117f207e48b44181896a0e5c81187970ea61bcc35986630306063432b84f122d21644837879882f72d1422e89b0826f12940a98133836e05ea080d1c9205e2de207fc4f91db500f6043803d175204dc6aa8bb681b7165406d83fe80b302249a2403d978e2f0407f8bb7007a01645e18429026604040ef4133978203fc0e28bb682033e9c0c040ff80b22f0c21480870966461c27e8b81070604cc5dc832306c240345dd83a900222f241c98bc70ea2143c84f877907ca46842314059810e01646098bb680b301642168bc080b303fc5db803d02022e041ca805906a62ee21cac3c303032f240b98bba80b32edc02c8bc902e62eec5d183d50a2e131425b839a820303fc0808bb681ff304c043c087030203fc5e19311178d03fe04383b117522f240c080ff086a0e545dd8ee5178d0ec6043818123362f1a1cac3b10f090dce1c2837f173a2e441ea850f08f211b2123c3d50b0211e425c80608303021c0c08bb683bf0dfc5dc417382e6410c91241c5870a2e020c0c087026f2f041c29091170104061c28bc0810f03fc1ca84ed010e040401c83bb0f4e0d740ef873b0f1214fc09b8c7b191a0f0c0848c8a829f12d42588b3d06fe0f546394137810e040407f839509da0eec0ef8137029e0dcc5ee8c7d09da077c1c2837f172631c40208468829f00e427683bb06ba1cec3c4853f0e7e1bcc39b9021180e075412b826118964014178901d187504de07f8395010e040401c84ed07760d7439f86f31e361cec3c4853f096204dc60383c308e22d1209bc03909da0eec1ae873f0de63c6c0ef8bfc8203021c1ca80ff029e040409b83c1078e060407581c48303053c080813707822f748cd8c82826f04dc080814f010e0e5407f8181218a091c5f2853f0f121e6c63b8bd4848f03fc1ca814f020204dc0c083f3048e137c13584f2848f021c1ca80ff0a7e1e2c3c486f30f363c6c63b8bf0838b2ff463f8bdd0a7e071478d4181848646ac64141378202053c043839501fe04dc63d83f70ed61d9437987870a7e31fc1e390c517ba3c6c5fe413782020f048d5837d1921042625a84b316862ce41ea877d1cbd04060a78c5b010e0e5407f8bf9082a0ef4631810118be11c408485a71889042607f8bf9072a021c0a78c5b082a040462f83bd18c60424377879308e212c40c0854316d61614633410983aa09845ae8c4482030ef4631803709620fdc080876b0ec604dc5ec86f30eee095c130826722d2311462880dd02f2211c0638c61021217ac63382470a5615ec1cd41098966118c0398109171d105601b84ed082a317c1fb849d0ed61d9463187050d661bcc35283c303aa09841338c51067e013c61a9355203a18748c6441586e6318c82f87890f3631dc61a43738cc612c40c1818d0cae0f0c238840507d20f9c4a18b5320de29aa0a7c08701fe0e542768663096a060c0c686570a660ed41cb875320461acc3798797029e0dcc5fc436587c62d820a7c4b5072e))) (q (q (ReplayFast.packedGroup 6 0x33e6f386e6813301f48e3802480cb01948488d2c80cb01947b98d2d0762369c01684ff23560ea41e383c11ee23d847ba85330b0a3aec60b852b077e149c7708b690bb607048b08085069a3554012816301321ab481186990732046c06784650d810ec66968f530ab213fc1c08f5d156a3dca0bacd1119d905c60b88174875f229c763896a872f421427b43958d0e1a0c5ba40fd88aa03f21bdd31d263d00be13580e5005d0dce45f876e86df29bc4b58e8114a90d9601d8ff086a70e6c17e8596862709dc8f642f184ce3b9a149c98b0a86263a0bec97712e6150c4b541258896111c092909e821311cc23d8379088d007e89d90350886169c00f81bd102102be01a8163021100be0178d3523063e02017cea3004a00bc1788f7d1f0213ec6d781631dca3d9c1d98b790d661e747c180af02fa1e641498c5c85e34c447c040259c6a00fc01293111c51009671b8d791c6a161417883bb06b22ad46f784f91c62260401242f19c620dfc715403f807e4244669403f807e35e46f78e331c6e0bc40be8e2d078246ac71a42f19c6a161427d84e9230631a2149c56f09d100fe71483851c6100966758e131bde164c27a8159007e1e44357802516ba38b201fc5931bde38a401f8159046e141c39f87390d661a94451863709de35e2012c5b50f22387c01241e384ae17240f1807d0b25084e2da859283b307643dc865f052500f62fe80db0b7e170410940398bf614e401e4033807200cc01f8cb685870b0c0728d02858733b48ed8ccc8563326c4bb82d514c508b608c81af00de39f2115c2b106260fbc47e89d906de08ac50885d300e2106c501822d13d20b0c6498a0c85870f9c18942b184560bc4508422b86de0b0c501895704560fbc74088fc84570dbc50a82c31406255c16a822b13f617a409385eb13b20ac474942c386f60dbc1a9836f12ae11841b287c30da21af44ec9149031244a2115c95706de175423082c306e6285446587ff11fa1f1439988c7140608ac1b782c306e6285423085d50ffe1eec38987070fba27621b9c36f072a1a1c1b9439586de0fbc80f88fc870f11f44a5422b845627a21b7ca1712ae0c4c1f788fd00de0dbc50c83e7141a028c4ec838714061a0c168915c870f0f9c50683ef11fa255c03781af20561ae43a48e7b1422276435a8707045a27a4742930d13f50dbe4ab83ef11fa01bc0d78387237e0f9c506902b0d721b344ab836f1406255c1f788fd00de2104006812d13f50e1e4ab83ef11fa01bc0d786910946284c507845d07ce283481586b90ee61614464857f264a0e6c4fd85dd07ea2842189c957142a0c4c4ec838711fa2854501868905a206c47718e9309ca27a40eb8c6d14190e1e1898a030d12255c6738e270e5d0dbe22e8a0e862727644ab836f14320c4c5078fef00fa08bc47e806d070d0e4e1b592f8870f255c03d845d19b90dce1188a0286df0c4418189ef13fe46fc30d848706e60dbc84c43738d021f443cf905b06e50dee11788fc86e708944f4436f8b6a283a1b2c4610bea0d9450c903b141d0d9650785b3062627ba1a9c95705ae2762187c1d718d90bc62288a0e85230a448518d39085a355a148ccd519ba104c66d428988121b0c41c801d023e4a3c156427b86da1d1c1c3424186e21f62119cdb11b8908861f483ef044e33c2059c3e10df202ca100c5df107907de2bf839a83eb3ec41c28d6c8393370c1c18cc6838b0cfc1399092831b1794956418b9bee10dc762418390e2397a0bdce0111e6115c4a6410d9a3610f4706410985221ab45bc40e584ca0a2203cc59d04f219343248645039201e42e08183264a0804119830d04a6039400a900d0792376a03cc279021a062c13c859d031a172c0bd82790c92191427c830d0b3a094c00e807902110636324864d24ed062e13c9035061a40120c1c279021b0c348c840e584f21934324859d04a60394086418192be2554164895282f7167413c830d04a60054883417389f213dc293414f90764182086c023074e2354267810c82430a8c28c81f5003a19da085c3ef001e0802084c37b0845010e1de804280130024371410180121aa2071c0090d45036e32481f6814b1304052408784421fb203ac70f03e9013e3fc86650d3a01d4730403d89f2152c0534009807a071406d8009009e2f8c21083f90d421cec3e08c9c809f0424080837f038900260848101010e002402784b901c607141bf8c8a82130024027806189720f0c25b83d508f213140304101820231d2071c3c308e2148c07141018012013c1e184b901b6071401e83730f9e2f6c216810b08e20404084410b838a036c004804f078612e41b987cf17b610b401e82f102030eec63c404fa37e040406d8663096a013c1f183eb021604dc50d8b190f6a2d8a085c04f07d60f8c08591bf0cc612d42588b1b16ca1ed408081c5007a1f0439d8789077612c424f889d1875013e01e81c502160eec09083e707d2013a090c1010809013e01e81c502160eec8df8101001212c41f883d707aa013c0a78ebd168a1a442ee81210dd9013e01e81c502160eec8df804f01b612cc5a68b4f026e09ec508410b995600240e2859f193904060e28101021610cc64a410b8202036c5f1410181b605cc0e2400981b607140048101021605ce216842517c9042e01e8009021605cc8e490230e6e036c0e285070482) (ReplayFast.packedGroup 6 0xa6014822f14bd00a653f889f005600fc075831f151e00a451d8aef07da29b2014c0eb00520c245294029849a291c015803f01d60c7c54785ad113e117c19a81e7037206c4431861b235222142e980bf09162a145368a87024e12a40a9815700510936015803f01d60c7c54785ad113e117c19a81e7036237a2075c89f005600fc4f083ed14da02fc21f40e1828e040a015c69114fe0cd444f802b03720fb493b83e9019629b453b834d08ba0d6c8d580652416007c66b9245150900ae0708a850bba0cd444f869107d209341f68ddb05c2291c08b8a7f1d3a117418e8a6d055e2a3c341925d1b8a00ac4f0839f01d604da126c2e503721a4424640e1855e227c08c824d01c21cb43ba86cd094e115c4138ad5148e0b8451d80f914fd129e1b683e914ed0936601889e81c3227c0d887330da60cec3418a8f063e29fc4f0845d24650346594850d1345014e12680d101c10106020904700a63a6a087c10f0f65127e390860f007d12762788ff688372db420d44899b2207fc66340d381a6378a1e8c33f00490f3e24d858e8413478c80c8c7682b30a54427852c80bf056402f826704110ba66f58ecc849f06ac049824e836b1ff40b340bf817e0c7c05f8487036a0ba41e7849512ee24540a981b707524c8403d835b07710f3e1e780bf036a121c4b78a59121a457c740803e879f0c5405f42e985d22a0c2448a8a85d312542478a7c838f0b3c01f41b5890e02fc0da81c725de00fa0e3c22f07de17ac0e38495012e29fc4b78a59110e15542a18570838f08bc1f78a83151e25dc531845f1b0d02fe1d480bf1a32277424d8a82817f127424b80bf07de0fa41178a5914fe29cc4b78689063a0c341748a391dae29441638658817f0c5c243849d092e124405f890d0126296453f896f00de0784163849e817f296453e890d012614944b7819103260f9c03790d514e60e3c05181c7017e29ec35a875707a20f3c32a836b25f2221c253449f863a28e224ec48713ba12244ef849d095a01f44a78ed713ba0ea41ad9091093e1374402449f893e3352256c5c304a1127624e894e893f4d14128449d93ba0d6c01f83a9093a01ec402831d13ba274c76b807d0b66164c9a28cd4893b00fc4ee845b07de27841178d8713ad124e44982e7248d123600f84bc88db0af41768064819f033c40640ad9af611b2014c0ad00510fd66ff83f488db33143728d68803300646ce413985a204e2234c2f11e5908b622b822c824319a4090446383321d0222ac5db1175114e1688e92872b1a241ca41cd835207320e0c57b0a1503461f781c081030204068444b86b2207a224c809073504e60d88138888f199c6d0443d88a6123219ec68b0bc107260e48dd684b739cc7f6420984ba09a46f6405f8b26017c12d815883bf236c049894e807f00fc21e897503be2a0407c81e3062a00fa0efc317007f00fc5308a8d0d122a041048a9112ea06c419e843703be29ba21bc543092a10ce45e92c08413298401f8a8d0d120c7c4f1820914de125c4ba845d209a0c7418c420994c200fc546831f13c643ac0efca61007e2a3434483e3238a29e201fca61007e278c1148a2d07de244c050831f15221a0c4ba81b303bd00fe114803f15220fac53783ef02ba380c530868312262b3c516403f886e05741f789131c060f9c53c80a3007e128c5408a8906b6082201fc15d063a10cc40682ef00fa00fa21ec311063110de1f58a6e886b01bc26d8189004d10ce4ba880313c5109e4b9806f1221108603988f08837289c72c8a2287c30f84115440984420fc21f0c3e116ae2d2a081d0f5224a41a2025c1031366106c4b5822712f6155420489a100960fa44d6404b91421ed43d6822b0e66012c3e6441b8812268408189b3022226dc34088e70366106c4b583af046a4ac45fa86ab1dc6139416286910bbe26b42b5839b0c2a3f5439687310e5e1bec35e879f018215cc08189b306360c1c636822b133e075c4e490770405106e20488e7020626cc4d08c65135a06cc08889b70d0225ac1d78235061e156a20ac1d704451026117831511ce08ac0d5840880d301a404f915c8813040c4d98111136e1a04112896b25ee25ea088c31d02220c5c95882ef0811044618b831d17ea0444204c31f07ff08ac03e83fe82230c748488111063e18149a2822b00fa06847218e63070a3382088c317063a2fd408189b313421a2418f830d0456267c20491bb090e06840884409862e26845fa82e5130a1a2c9928623136213844d7410384620fbc1f389ad0206268447383af1e81040e2c283ef11ce26840d9896b020626dc34183e7214e26b2202c3ef07f21014484823106dd101689a91ab255a0d8c1b08011099a1fd21ffc1a100490fe68d593450c1d0bd61ea82f4849f150c12743f780ca10b401243f59a7634dc6a143e5a42223444c582c913990f8624c849316890ee622e91668763257c1638a08821b1a443134031900e04341309288805b19bc3f082a904ee20fa000c3b1212200cc6aa9091005a00046c9803119950006805802d07620f2c8488033196e13d48628eaf039e33241d48cc1198a000431b90230f2e4002016c02d212200dc1d88cfb233600ce01986f719de00b46c743b1a1223fea1ccc5610aba157c4449272869b183c84d93450846100c3488536838315842af9200823709e42ce80790b99)) (q (ReplayFast.packedGroup 6 0xce08e8229025a089c10e8897053a192c295868b1bb60f2c311861509f60c74363909100660abc18b830d09d6075c18f8633174e02cc073903506d604441d7822b07e604f4396877f0f4a309c5898ac316062c442b9934f028e2eac237413d8e921bec1c58389040a11741ae83510e7233a46898cfc825b0c7408e831705c904762c2811c824b173c0f99324823b0c7c27d831d062e0494295811d044e04f42678511043a04b209ec1bf04a24bfc64f809900fa1e440214125862e0c7427d84cf0a220c7c2c29091089e0474113821d04a206fc263812d25fe049464f807d0fb2010c563412d8d16191c25584b9264a04b41f8412580fa055a08ec4d10d162b046ef8d17003a0c3412941138bbe377a035c3ef001e0e742604043a5fe185418f831d061a18cc1978041001243a4394871b01d601ec03e85eb00d6010c67f80eb00f63fe465b81d119f233f467483bd09da1eba035ccdf0b26338c11a8211196a0824667404380d635c46b58d0f1996058c021406b80d609ac4f8813d157d040611f80da80130c541888335134600242dd811300820c5c08e8681035e04044ee411380820cd44d183170012047434085bb035e03cc089411d944603cc571400980fa0c5c19f802500122b8c4608a8280130cfc03e8025001227c446089dc801301043408335134606a40048927022728e4080c22525ee059a004c33513460cfc03e802511820ad419a89a30082243452281a906060894528888102ce0c9c0a38a7b0aaa028408c810100121c2438e87b9049a456204bd0ab0c19010608e804115be025c01487eb00fa23041e8409780822b7c01480971292047450f81ab164e0b1419b87310d7a044c4c68b63024a06160d58d8b066d044e04b8113129104961f18052808300a404b89c500820c44593411d938a0c545938097008200a2089c0710051025e08e8b71045e2c9c34189c50362049404b8029067601cc39687290d9a1efc38d8e8716ce07745b79237022605042ad85f715fe04540c281d70ba209245bd8b09046e45620eec11d16e204941178b27037200a44e281b10d060cec39686cd1d0e2d9c3948707012e1a441f48b6324ee20a400f8afe824b04941178b26823b27141178b27023a0c741178b27063e287c56f81dd0d1a271491b845724ee2d9c32685dd02be088432541dd938a06c419b872d0d9a0774014426980fa1fac012404184d2287c4a4806d05a206cc18f8b710d060cec39886bd00820302134c26900a62524049826e84d30ea419a826880832524138827516c60b4450f831f16e201b41f18053008209ec5b5404180a601b409b84a50636010486280ac84f706cc341833b0e621c9c2478619229e0ed48b284da84e32524049805304e209d603681b3205509c61f18b6284df0b444a481b31c2e252403680c084d32524593805307c6423c5b187310d7a2632126c1d7046e3762092c02905a2271208ec2d1005103462c280d1126e032411083e90a56093459389a3012e15541f6805307d22c6405482210d220494591934b023209ec08e836d04ea2bcc6e0800b0bbe097a092c6910249093634889a308ae2c8c092c5dd024a266c1cd40d1849a161459383e31632154c05189a301a208b41228b230d6a1af43ab87ab2382405c1b58b2b25f2064c284424d934616148d5805300de424412680c11b2e281418f800b1a82214c05682f51a9109368d580530b0a2c9c84886b90d6a1af43a4877b0f5615cc005831f140a093424384a3164a0524134878d08d60eb469d838908ae11841b58b2316520fcc3be42698ca2196c2bb424d815a014a0f1c27f01b60c820abc2af058603941ef82691be60e046f8412d8a2a48341ec412380fa16ec012405382462c34533804b0362014c0b38097045225045a3868909ca114c1878b3880a7014c0c1804b02462c3453382d1036201cc4588565168e0fbc4a080a10652136c2948b4b025a2bea029c123161a299c025807303c6059c0ab8053001a2bea0f1c123161a299c02582d10452089c5a389410d12009c0c7c189101d055e0918b0d14ce012c16881b100e6059c0298e8702822d0c0c481150bd215945a383ef0d2a15fc4a0839b1d02136c5a48b4b172e188c45640538d9e1b3435d872d0652014c4d289408247012c1178941044a059c1188b4714ce06bc97b8681062e2d2a075c0eb00e601c447540eb921a01bc4b740e18336444203bc9551afa253a029ceb70095013611880288057014c37a4029805200ac52f4029824625cc53f8077148e038451d82b5005224440d780f90a9a00fc19a804d05ca278420b802480ef048c53f80e1147616d44b980f9005224440d7802b14be1a0c8a882c70e5a1c44137823700ee00fc177924d20922a1203bc029122229fc4b9812301c228ec0158a5f009a055c4f0404d858e16d407c91510e5a1c44138872b0f2a1cc436e8683093201dc5ca818f009a03aa0abc69112e6048c0708a3b0056297c8a8872b0f2a29fc2da915f1cf23b62015c02b062a2782070c12312e629fc188831b060e297c4f080e114a5048e547831d12e629fc22e8a8f063e01f44b98a7f13c203d40149091084e3372075c617170d00ae4b98317062200ac51d80f30606294c54781bb005224440d592ef090e4a1c8a18a47046e0b8c2ef8693044a0a9c2888122805728ec079815d03c5) (ReplayFast.packedGroup 6 0x98c4d18af3056a2b1a03dc3ef00f501de03b881d1119062e049811c820f142c744402f805e0092031c4f50939014602a8234803b42440c590bf020e018c0288ddf262a087400e81db0bfe113a0edc5110fb225e40ed858321410146028851100b6013c14e913b05c21f2c26484cb09720902028c7d9009e07e4105829d2276076c10e8051051211d4387834500aa45fa105c1f90fb2377c98a821d003a076c17587e480c7041c2c2851b1d66173c90181070fb2013c02d80630c0e132c25d81a508ea35620fcc607068e0bba031c1f300c617cc2e79067240605d408387d9009e0e6c239867b002a008c0fc820b0a5507e60b1822706f505d60ba8d4319aa10bc69d41db8fb2013c2ab839b08e63812083c8b7020e2f5a0c5c1d702d607ec0c590911a764ae46cd418b82d607ec8488175820e1b520b5c24d03163aa2097c1f91a0904b62fe86030f8e14e43f340ff834a05c470882ac81e330ac1c2817481cf0bd421140db93962cda065c6c525c502be6998d25015e32f2064c2571ada331c6a8845919f502a607383c900a5015602a822f07da02a406486ab2562206402a83ed045e1aac1f780da819302a411780f10dce0fbc06480cb07d2015429583ed235603fc18e812c81e30fbc064805501b7042429540c981520154113822f07d20fb406583ef01b605ac064896508da04bc05f803f19ae3f9c7dd8ec3096e304c86280f11122096c7318fd905aa1ea20b5c0a900aa08bc1f480cb02d60af466b842282d701541f480cb0d22100c0a8c423213614da06dc0a900aa08bc1f483ed0196036c2118cd7069a0af206dc0a900aa08bc1f480c9057a335c89d89c08193015406440a982d6036c0a880a881b702a406583ed00aa036c69881b987060d3c7bf416b80aa01920a8c05501960fb46b980dba35602ca054c055044e08bc1f483ed01960fbc02580a914aa2c2c0398d310a5603fc06d8d27037e4a0a054c1b102a200a45538b3f00e602a44218b4f02d61c2c383875d0e522b948aa836b16b20fe4109416ba0f220a40eb922315f905460d888c70e5e1e7c2b288a11545042640c85df01be4582064cd230c1d015611381b9045e0fa4160805501920884261810905ca225489d883305fe0de2084c1b905824bbc1f780c9077e01542ee83e90442130c08488b90c9605441f684ae82a30c7c184863081930b040dc92ef00aa1a4411780c8822346ac609815e8193057c00f88c480ab0fbc1f4822705821a4402a832d03720322078c2f3066102e6262847907421f1c29181a50036008c22440ab8076486a02ac1b905824bbc34883e907da032c02a805300ba08848d584c326960c9a02ec05d08460d841be8363099e3f8400983a30075017629b8377119211ec0a884ae80ab06e416092ef0d22089c11783e907da0fbc02a801301560d8c05c853b04fe0b94326837302d6223c9318e79061603c202ac3e907da032c1f78055047622e48d5934b07ea0e8c02e804b08ba01cc0ed8a6506da29a202ec28b0a3e3ed202ac1b905824bbc348822707d20fb40658055017217f4315834b08462be40888a4305c201721a5c0cb07da0b040dc92ef24d63e7c148803b00e6012a05cc1b925de49ac3ec405585821a44113822f07d20fb49a290c506c20df41b18ae91166133c0088257029e0e8c02a8af91fb1015606580b9113221ac7818c1508b20152064c0c906e10ca620c841e864f1314119430f81be108a160c22f01960b02171c0bf06c90b0641082ee854f150c21940ffa69603fc0df429390da014a13dc41b07c109d613e876684e309dc668426f84ee01141a5425990c2241a126c1071be210bc758424987762fda10ac5791e6d084e848886e841315ec1eb840883bb161445c40b38166368c65e838500c902ce16083a901663d3a0e8c7711d4106a613282591c4906062448daa82e703e4109416792a223044b782c714b1025e345809682c70a34083854082b71f6400441578dc2317209ec4210051047e149804a823b20bc0c082cf076104461d486131b89037e227858501b7036c27c83170622215429340db81be08d406581110bf613e42be852701b6143c08e91ab023e1aac096c2151a92150c2978028823f08ec437411d81be0fb411a41118bf608ec27c84e90556047c6ec86010afa0d4c11d84f909d209e46ec410f99ee358c6858cc281bf180427c857d09d2149c0b98227044631b40ca80df088e0fc206fc645060e215206ac58f1bf903362a9902521c102be44e8d06810b02148d580cd01aa18042fd80af00a5035604291ab0d4d03360428d33235634941db83ad1a5e033469440af9a4a019421283f7082634bc695917d08e613240b9408581aa0f1c1e08d2f1a5201946aa91ab004a0ea465e8d33085200d40b1808516f202bc3568d2b20464cac8638465002a310a06ac0ff10dd033677283c301670bd443740af81aa02ba019c11d00660c5c18e82ef0a4208d4110811d063a0c5c1778033063e377c1868521046a14443db8623019a056a021cea70822037c0274033825a04741138229043a225c311852b0d160a74325831d0d8e4244157831709f6134418f803307920f8c46a85451022004c0118e3b021e1fdc8074033825a144408e82270452087444b86230a560a743258317063a13ec26884cf00662f2c1d289790026008c087804301a1)))) (q (q (ReplayFast.packedGroup 6 0x2a7c063825700ca42441768cf704520934589902b00022d6c2bb80c507160e345d78551013e0252066c4050ab1031e35582e500c900d607a812b01e600d4071404f818e2b3402783e902a227b40d5816d07d2000418c804f018e2b3434281550146022425583c9071e03320b6cad10d0213945194155818e013c1e5824e82a328cc0638acd063e2b4434083e9130606bc272804f958a05444c183e900de031c00083e31586013c0638acd07d2000456885430d22107473c89ec82a3203418c80c7159a0fa44c1814b8d0a118409c87ad0f8a27e209cc6bf0da609140c49148818f0fa44c181af0d2a01bc1f383eb0afe16145628ac3045a40ac56486b50d6e1dec36b80c70002057c0e885dd15a2152c31e813913da024c42e849b21b218bc55e41398d2a39e497a85cc818f0fa44c1806f035e0f9c562902b0d6e1e5435a877b0d721db4366822d15920fac561857f0d2a0c642308fdb156e17a41cd80c7063e2b4456385c906b648f424a843906fa3ea2063c61513da031c565862315a2138c56340c789222bb2027cac3159a2b2c568848f0a861a048a2912d0fa1000618e831f000e010c000831f001e01f40278089226a46ac1b1804b2372004400a8865018e07247458e3c809f0c7c03e800f04a20abc3458139009e1f6432384ab09720dd4025815f0bba161484884c30006093c1ed823282730c7c4ac89a30272012c1f5804125c20f8c4dc413981aa125c24889c2826b01c412c40ef801e0cf2021c00f0d1618342ec85df0c1e3c9c327866b01de08fc18f807d000e121c000804b235600cc4ac89a303b60352019c00f0d161f643d9918f107205549174001863e003c037800102720c74019860f212201f48d5813502ea024c029403382720c74037800f0d16052c25e90ab23764bfc0c986090c3e18848d59091015a0b94019804300a500ce186868b081e00cc981414b863e01bc0008139063a0abc243807d029642548e381850341052e18f807d00de115c22e8053041205b456e4139863a00040a883e30d16003c18f84a721560224304807d009e11cc21f804101e604e40684001863a003c000806f063e0c34255808907c647f484883c9001e1a2c2c580231c7605d42cb84bf13e1000618e815100de0c7c03e830d001e0944127831f04561a2c3198209029646e430788b31d1242ac46b8839212217ac7db824b06fa000425f8cf505ba3572125c0e71a41052e0078251045610248d590911a4205d46bd838f049628040a58a1c8413003c0af85dd2356424469080ad0412192a125c04121d2281211fc00f0d1647ea0a8c31d0b0a003c3458abb0c1d04f6038813c821701b417f400f81be0c5c322800e80d702241b0403d834208aa007c03d00d642442e0824f06c208fc007824b0a7a0f54211403d80d600f41f1808921221a2c4288150807b00f4028406b8b7e170408584ad00d61a2c46684a90c7a11541e08800895b17041b084a98b7e1704085806b2122233431e8558894f12ac12740098462002224ec9d1077500b6333802c810b08ec04241218cea0482231c19308c50dbe8488d7081af0dbc1db4081835e035a01ac035010100ae0158874805b19c401642f785ee2ef20fec1fd049900e6300803883ef161c0fb448d86e201c44bb44898a86269a23dc34306a511d6201812288e701041f88ad725c22b1a234c45b1b0503c617880f108d110662dc80e51bed07b60f6805085f336ac5248dd6856b3de47f985ed1fcd0a7620c82f9058e0ad414e446f8b32279a235c58d1b8d029e2cc862d014d116610e805083f300ec6b68fc30706040601d8fea80ab01540fc400f801e040212cc05504b104f602a813c85f3015417c415b80aa056a0efc05503bd114e007895c8893015487b412380aa048a004c055001100660078018888f003c26a437b80aa0dea0bdc05502f500e60078038807b003c01e437580aa0dd221fc055138d03ae02a80ea816f015405b400780aa001a214c00f0fe50cbe02a832e884f003c2f1440f801e103a210c05517610c060078300875f01541d7441f80aa21ea20dc055207d106602a8724882f01542dd441380aa309a0a6c00f0299092e007824a847f003c11f441180aa4c4a204c05511f5100e02a928a87f7015493843f980aa23aa1fbc05511e10fc602a892687df015448f43ed80aa24ba1f4c05512410f8602a891c87bf015449443d980aa237a1e8c055121d0eee02a8900876f015448443b180aa240a1d6c05511ed0e9e02a890687430154482439d80aa238a053c00f014d0e0602a891686f3015448c437780aa242a1b9c05511d10dc602a88f486bb01544a6435180aa24321a6c055126d0d2e02a8938868f015449f434580aa24ca196c05512550c9e02a88da8613015446e42ff80aa248a17ac05511f10bce02a88ec8593015447042c180aa23ca156c05512290a7602a89308517015446c428980aa2392131c0551275093e02a83f0849b015449a424180aa24f211ac055128908be02a88ee801f015400742279d2a09ac7ad415789d200ce06f8032825f4ab406f81571a6a04bc67f4157a566055a0fcc029146a28fc48189d3049e28c20e8c1f9037d06a631f81a903a1088629c83a707c61d82089c1131325080634783fb213608a41004213858a0b2401f420b80763dfa0c7c18f028107e606f840283b7) (q (ReplayFast.packedGroup 6 0x3e436682ff001a0b841a2407b807601ec19f801e80f7012c0d7808b045601ec1d7831f0b0a0f9c01d82af02721d7c0498b410d06136c19d818915cd024e0518441045a136c32a8b5107a6057c1b5934508450136045822b075e0c7c1f3803b055e15bc53283b714e2028c02684db003d02360858a348117012c208807f075e007c01d82af00a603d4966813e810f161400d80c880ff0cfc01dc07b019a006c01d8da52356082a01dc08d235601ec00d807f00763b2c0b7849e80370f9c00d405d81423f02011c135074e01cc144401b810e08c4848802304fe08a418d82af071e1a54049858500360e440af808b097202e4238805c8117021c0118585003608a4071838f055e08c418d80932122390405f8ddd093a108420987310eba445407489da803716141c78087055e08c4011831b0452024c34a909104e60b84419842300362dec0458e4101f9006e73a85390746004c00d8e3906d103f605f803f1bba077c2108e810a620f42045c0872122008c2c2822904e620cc21184c508f212e40fb829f0116069426783fb06d103a605f858f06ed024e00f822b035a0cdc39886bd0eba024c5518a651a3e0d1a049d115145224b41bc408780f61564118807b0b0a008c202832301d217ac18d8307063a03f404980871b55024e2f5841f00ee0ac4038806f0126126c39a825881fb101401b841f00ee024c0e440e981d2101403d85850046080401f8229063606044b2818d01fa024c0bd40e9880a01ec2c292ad017e08c4011831b01d2304c307803f05f210840ef82d5010d03a69a2860f056a00fa046c07b0ab1008e2c2802300f615640668231011a203437393450219023603d803703720192011c33f05de0b9434785df0a720e8c280833f05de1a3c17285df0a720e8c011839f01d215fc992825f20a60d4c26284830641022e1d1808d0036008c0458129034903a611882291cea03a429c868f05dd03a611483a308c6038c14a808b011a069444587ef1cea08c41cc87670d1e097c0db832081c707c44cb81ee813f027c06240e19022204a05bcd811c9e3992057c45d00a501fe609807e8143359c1c18fe6810f3dfc940803b077a3de41218363184230747b640858316100a041d091006f34cc67680851a62021c1618d35197a00dc0418d2526223b946978c1b06ce34a2043c0831a4a466c69840839a660d640418d35010b021469840839a4a020c21580648107021c6838d25197a1c0404187c10d3602bc1248737028e40848f180a120d5021e3368d25242633b202dd1e320ee1c0c810873d0f2e141c2da88a280ab0c4402d9223046206ec34b80550336067c6f382a5055614ac33785a10eaa0c0c1298015078a0d8c211405580b608c40dd896300aa133426b85e7084e11ec2b3824e80ab06ec02d896304621a5c0698225062a0c5c18180551bb233643b783bf02190156848852b255a00fc02a808703522674167817c810f424429592ad2446258c66c80b70ede165c161856309a20ebc44181990e9a0f5c4258c2105c5016e11881bb0d2e0384263831101c60a84074805b033647fc17d91cf0ce613441a4821d029e0044089405b837608c418880e3054203a415180e1098e1a5c0d2808700b619c42668353002a0f14089c369084503a61df851123fe016c0d240e38462089407181130a55038e84880e1098e108c1818317062a089418882310d2e034c02b934500be345c1bd80551ada34c4412811e81c306ec34b83112092049c2f480e105fa1694289819d1101038682481270bd20e6c04381f305f6065a069d1bf02f20c4403e40958cfe025432f865b0f7a17c204ac67f0aee1e943d187bf0f2a11aa03fc03b01a60d941d98fd080db113c2114039801e183a00fc04b049a29540d7801f161e08b45858095162a000403f8b1316b64bdc54f80b50ad6074c126801f161e295422b909100da3584126801f161e08b458581af00fe2c4c52a8095162a00045ad92f7153e15ac05a86f90d2246ac45c80e3036e03840d282230a2226442a480391e79038e03f824d003e2c3c1168b0b035e2c4c52a8095162a00045ad92f7153e15ac348806d045631b40eb851109d200e407180e90bbe4c948298615162210f402940e9803e2c3c08c824d15e21aac2eb811681c7093452a806d2122007c587822d161601fc0d78b13012a2c540008b5b25ee2a7c63681d70ad6046419080e301d22bc43558117a43a3a32074c6910bbe4c94170908300a60e1c23b832881c71a442e8839b210611dc23e829280ff093400f8b0f045a01fa04ac24d003e2c3c1168b0b14aa1f6c1f38b12803f012c0748b13003e2c5495880e2803f093400f822b039a03a452a80711626025489d836b13aa2c2c0008b5b25ee2a7c05a856b162e012c11181d7022e09140c3812b040a1bfc36e906900a504ae15781d0822f1ae43a486fb07160e24102820308ba0b2c67540e98096093404a85e90d2a045c89d836b07ce2c2c66b90751022028c17080e9048a1ad43ab90ff06a5045e1268a55012a049c2f4807f00964ac403880a3048a1ae437d82ba803f02540db81170d22007c8af4117a562012c58a805308be0c7c58b824d02721f1481d40e382960932063c45d26a1025604a805308ba012a04aca5515e210ec126804b03fa1aac0d7811702821b2436787070e261aec3a5879f03b2) (ReplayFast.packedGroup 6 0x4148aa88730e5a153c37d8071040a19040eb809b0319004e010802b0d120dec8ae818900260004016811f027e1174013402d804200ac6ca8c2280430abc19a8109057d004e01581b300260b44074868907c603a401584e5130d004e1f1802b00e2004c0158001019222ac0894013805601c40d98ee30d12308c8e28021152a156c009915c805700ac004804f07b200b41d882d106f6020a016c2af07e200041f6802b0012013c1ec845d24ba0bd40d880fd1b52150c0e182fe805700cc01c802b063203f400083ed07020cac2aa802d06060fbc440861b04720f7a01cc3b1063203f41f0803301960e02019c225005500b619f802b88060f64027831901fa063c46340138136153c20a4009801246fc19f81bb0d2e0744009810901a642441888225060600ac016820f02c6068c06f8492805b42441bd829102ea068c1874013a37e0cfc45793110c1d000e2ee92f5000203642e6859b08510006517831d005a193401d800100720094019802d0956004c988868d0fb2183400186df062e086201dc0390066000401684ab00264c4425184b90d1a19bc33a80a50fb220e43ad81bf0a461b7c0cd4039806600b4009931109461a3411d87d9007219d41758838807300b42518013262200cc11d87d90b4e12ac8488175000200e4046804a806700cc19f8033002600b4255800100a60bbc98885ff0073192c04386de80670004012831710fa076c0078db680030c7c0aa802d094612e4346818b000206f40da855500660abc19f80070042471a019c31f02aa00b40c584b909461a3400081bd036a15542d384ab06ea412418b841702aa001c8e3804320060082000c013005a4c44848831f007a000405984170c9a1f6418b804310f9000618f8417005a00f400990912622121c157823b0fb200cc69080610002056c2274001882e000403640338ff6268c4ac800701a9004e01684a309560c7c019803d0072437c035837d06c6133c2688013002a0e9420681f906d60d3c7f04039863e00cc016803d015600b4255909101cd00ce0168039095600cc01d80551382015c36f806122761a7a02bc02d094612ac035837d06c6133c2688013002a0e942068e4d1afe0ed472e40558bf202dc1be82431cad00ee019802d094612e4255868d001e057c1ba8e5b1c7e0df47214033805a062c25184b909561a34029803b001e114c0af907b06ea00cc1be8e5a807700b425581831cc500e601d8055004a00b401c8487063e015c18b8475023a05bc02c86891c3a3f5202cc31f10fa02144d4845d1b01015e02a802d0c9a067a02ac02d0072121c18f803d00aa0c5c8e3405582aa016420b83351d0201540328c2308b61cc42c7895880ab21f4042845b1bad00ee016864d0072128c255831f007a08ac02983ff0822067c2c9821906320c140d2402d805a015402b81570075015e18e876680ab0c74016868d00aa003c8dd84bd032a088c03f4055805a0bbc19f802d813200b402b91ab01de0c7440680550565015e51780990d1a0c7402b800f037e06a4004816680af0c7404c91bf101900b618f89fd005a003c04b402d862e026402b80a9011200b43469223035201e471740a9862e02a404cc1b9063e0c5c1f1831d000e01f409181790132009419b86890002471402c8129031e2a4c21789b8837300b418f831d02f2048c18b8099000e0cdc397879f00fa00940498c6d000206d497180588253001c04c8179066e1a24396872f0f7e1e7c02c92df0cbe17c202cca210631015e18e9002805b00b434685cf00ae003c32281290e3e2bdc0089107062e0af44494057862e00b434690ab0b9e025c25e8193089a2704236402d8d1a4a4402c82a900f21a34327802d04a2169c18b8057037202241b0809306c61334008801320c2088461986f883730aa403c84e701d600dc054c31d02cd015e128868d0836015c11084e70151016685585df0bce17a486e8059098e06b684884228353193c6d684e6811b058c04641a58b6609745aa9055160d066e18f819a8343478c1888198833f00942c985ed1cc506766728e4283370adc1ff403d895600f20ccc21100a1065e0d88e7e831f1184549418d8446014209ec029017e0a9a006c00d0279062e00684a6830b003422c417d801a07b20abc00d02ad041e006810682f70034198411f801a047a0adc00d02b50106006804082f300341344029801a00a20b7c00d07c905b6006839482ab00343f54151801a05f20a7c00d087d05060068c1680170034005413f801a219a09ac00d116904ae00683be825300343144127801a42ca08bc00d07ed044e0068ad8821b003458e410b801a2732080c00d069503f6006832c81f3003450340e9801a262a071c00d162503360068b308193003457540b9801a2dca057c00d134d02860068b2c81270034127408b801a2cd2028c00d00a1021e1e18f9680ff0034224407b801a12244d5404d801a079a01dc00f07f900361f5800c803700fc230845b12dd0036006858507ce4244026801b01564d1440a81f8801b01ec01d800d138244ec1c8407b8b0a0f9c026801b042e02aa026c04b015e0036006858500360402006c07f001a0134045822b075e0c7c025803b055e424400f82ef0362021c16d833b0e5a1b340c7400d811608ac1d7831f009600ec157805300f608d403f801f03621a0c19d85890e5a))) (q (q (ReplayFast.packedGroup 6 0x25b41f180d680670c44001402d806642440168767006d00ce016801300020034017803f0066000c02b80190672123202bc46100de05941564033805e00fc006802d00260004112803308c201bc1dd82ad0b5e39b2019c02f007e0034000848d12c216bc43f8e6c805b004c8488001089e0abc4068033056608941818881005a0034017848d007e25844b885af0bdd00b667d826704ca35bc0168ce0807b0cfc01b402f80e201cc00c400d801a00a2013c36f19c609ac67e402381ca00ba00fcd751ead005e26b856910760d52008c0030426010a005c0f5009d001e3408543004d000e0118003002e070c0054003802e000c003909100ae00f4005801107c6007c6b080df01a210c46b2401f86fe10941a689d51631000e848800b0942005c008835900a2007c02c83e3084639140e8827f000501661ac815f0d220f8c21188b30a6d007e848800b0942005c00883590256037c00f840700c1007e06f800b0942005c008801f01a1015e00b80112122359c06f8d6b1abe10ac068401f86b205d40af8dff025642a2005c0170022007c1ad80d12122005c008801f06b6002a00bc059002e007c02b835b1651005e02c803d04c6000459b8681002e26a40d784e507c62c7a02ec54308390166848844f00b211846b04059889e358422d89a280af00f48488011089e015c6b0400b9ada00040054057803e00046b680db08c201ea020c051030a05f43ac80a703c5004602b8059032a00440e080bd0319004601e90910082015c02c806b07c601b445283c1097206dc34880010022182445985d908fe1f8c405896700b9004600b909100ae01640db81910d22000427e91070022020446192ac8103046c13f846f051d01b602b8017007a424402c806b07c6064c0008b9725f241d40a092ad02be09fc2de406b8002007c8d5934502be35846b6854300f6115c597405980ae1a4484892ef26220f1c609809302223a2402880b506660df46ad4057a12234fc848804101be05d406840418d22015c095805925de0144035840b215211c42508443008101ae02b909100b24bbc98880df00c30fd4068405980ae466c01e909100ae12e40c981a71a7a037c02c8d7b003d01666a18d3b00020f8c6a08637048226ac590845713aa0e4c597405780ae3554307827d15d1015e8488d3e80831be4049403d8002005c080808b00e200f4071804106b6125484880af08ba0ee46af81cf182605cc02b403d808202bc8488059019a12841f18101002e01c4000808b08ba357c24c80f9007a018202cc0410202005c0389091015e117402c8061889e358202cc0af08ba4244000808b0c321194080801700e21a4402c80a1024e08b421e810d01f206dc1f183751aad0166057845d21220004045848b0202005c0388d5f00a20744157805907e61a4423280010116040425c8139037a1e0c01e913901f1016684890351d3a0b94148828107e9015e0288211021d010e18d8012802f010c02b83a7002e016452d896910ee0f8c52b4059874e00a400b85eb089e1a144b482592122232c5208a590b5a050c6b780fb0025015e01480170bd6113c52a85431fd611844b4401794b200a40008a63002e29542a1896904b2424422e8d62802f00fc0e1801680ab02743654017874e25a400b8a4d0002298c4eb814714b203d483486d90db61b3435d804f835e0b7c06340438002298a00bc9690616275c00b845d14b1005e01f8691074e0964021862f12d20c1c3f7801301e6013c040911f022a046415780cf14b6049400b404f874e25a40d78189014604ec52b86cf07c61aec6cb8a548087010c18589d68087297401483a70002298c4b481af0d02186452c814906ae0c1c009403d8386024a01dc1f51fd500b61418001005900e6142805f002500ce0098825038d00b600485c8804f126c1e787ab0fa6439a010c001139d006608b802706120064010801306220a2400384d2804300640008371022e009c184832700420a2400382c50ac9008608b800905820b340108487237d00ae1888012804f009c0008370804f00641458117004e150c24d82250512001c2194027822e012c1f183730aa60064145802700121ed4144402787c60dcc00c828b022e0b046e687ad0e6643d4112828880330c541fc800106e20c6c009828900560c2c00c85b5004e08bc24587b1055e1fa414e4027894a00041b8831b002616d48af8026805700041b8861b06160e72013c2c100320c2c1ce811700260eac16486330b921294013835f0095009e200813720724b6200cc027022e150c02582f306160e7414483e306e60db42a9831b002616d4015822f00320e3c1e687570f422282015c48b042a1f22013c2f306160e74015802706e500ae0db811707c6012c24a88690fa61c9c9a9822f094a054c990835b1f59009e08b868105e60a2408b84510aa615d40bf92c0803304dc2528018804316bc04a4013804e004c01089a2804f00b401c8013009e002418c80330d0a00ac00089f70356009c97b8225153500e60098315009d00ce00080c9005b004c02780090632113c23440218026013c0048319005601040a582d71471004e010802b00261f5c1f18013000228fc0098a39004200ac00981b3086e28d2013c001147d008601480138056000400980c90d0601c407482d1032e11740204013805606cc19a80130632) (ReplayFast.packedGroup 6 0x424476a8f0323c621aa018c00500520a3441680c30b26098402d8d76804b001474540018062095c00083a921220c4402882110016007c00a80df0dee1c8c82286e9204200d4675800504ae0144108801f01be00e40039091008a00fc6ff401fa122060400f8024806300040099091000e002c0228009006e003616280028003000400a823b0e46424437b807f04220ea4006825704fa4114005802f0dd21bc400e90210e7a112c01e400d8476005403f833f000a424400987150062143c722800d249211140b8895a80630014848803080030004019825700fe08448488007084600ec4bf82e10b9e41dc76a800a8067000413f909104ae01fc108800705c2002c01780330092173c6cc4049a122096c1e0878e80030004002909707c60382000d09108460cfc03f8005000e00040e18321078e4bbc84b8ae90322147427e8300808b00bc0054043800212ba01fc66b03a21a4443c4033a12235b2013c23d1aed006e002805f01be006a011cf0f23c63d6200bc00505e21d3a002c0050b3a005c0194005804e005c0098005067e008c18a8048804f005c013859d0067001412a800f2239009e0138017000a005402882e505320a5c14a8033008a037413780b10a0a46ec07f8e8903c900ce013801705ca0a540028015212200cc174800a8067009c00b82e5052a004c002801504d600440054027802e004c0028023008a09c200fd09103fe343483b8d6c802f09cc13c8307000e001400a801f0242005a012d09103023dfc83b8f14803f4244680800a802f1a443054011a12200ca002c01104ee001484b8005067e014400880dd108e09dc14b8017061605c41779033043e130c56d4017802209dc03e4005802209dc06e9091000a0d0c1818225062a40cc81c859709b2134409a800b1d3641846804005802209dc00f800506260bdc00b401f80a2004413b801f04360a840b8807c803f0144636801f01be113c3358836803f335c0d640178026424476982671ae5004600b801104f2425c00b833f00a20844008823b21220a54005884510d63c0c76a91e30e061cf400f87c1085a00bc670401fa12200bc69f40178022424413c859d23fe01e42d480170682002c0048225025e171c42440178022037c84882790026000c00582c5003e25941c280368023004419f801704e6004c028800b042200740179091004e38543e087372042478c667826b1a1d005e008800b067e09cc009801703f601440ce81591dde09ac7034017a12233541358d428023424400b82c301ca009411383850021005e009872300160c445c680510dd20844810803f005e004c848831100a205d40038ceb1e4e183c33583a9015a21640ee84b9096e005c8de8355021201d201fd091005e00f665f8d4123c6342201ac03503fe368c7ac81a11e1d00d68488cbf1a820684684401fa122007a014c26b02c1006e173899c8033081496884128017006c00c8029000606c400380430016057401a813d21d2070c014805310ae216c01e40358016010c0018001003200fc0148a830d1201bc22e8196801700d41d480430032000c0d88001005243a4026800b106a20c401e89dc801700640018043006a00a40d890e907c61cc435e872d0d9a002c0a7404d805206c487487310d7a1cb436689e500162a0a01ac0430032000c0d88001005243a4398803513ca01345384035800600640d88043027a08ac42d8857005243a439886dd0e5a1c443948689064a013c02a9057011e024402b8067017600d444d8169217205145358a4f0d320c1c3f786e900262fd411b916904d9015e00180190362010c09e802921d21cc435e80c5030e040c0294055800600640d8813d0002292a027c003003206c409e80290002292c219404d817e163a021c001055a001c00c8003036200a4021835121d21cac3ca830b074221a40e183b6808700640018001055a0eb4026801306a2040c0a38042809b0b1c74c835080870c1c1d0403f858e010a00cc001000e0024001803f0052006400192e100b100fe00c81b312ee00a40a8804b017e10ca01ec7310d7a1cb436681b308ba013c21a813101da03dc06280c1013e0152019cdfb1c1607ec670402d86220142010c05100370024003401581be113c00a866b1e4e13ec34884471dca14f200ad19b2306006c00980150282386200ac44f0c0e13ec80984f7201a0054423401ba622113c27d8607063a041c8098307072e13ec80680152356050405e92ef07c606440c981951dca1214111817b0901004620c8064801b0f748b14007800200b4010802f007e0c4400180070032107c0194007805a0084227802f001a00fc188801b00061a140008e81091a00f4008807721ea001c8e28056807b00047bf8c6500b2054200dc003005e00fc00682af007a006c74b403d805e000400c8033855a11840d891af0b5a03aa010c021062200b2010d091006600fc001802105a200dc1768287005a06c4000816d00a2084412b844f0ab635b467d81d7038a0b440d8833b0e5a1b34743835d017206c4168855b0cfa01a40f0850303aa1bac0f440218002000c0b6803f0032008408581b309ca26fc1f1804b00ba150c4af80111b5100ce01682572122113c6b68cfb0066014410892c28067424401e802d0066000419a82d505a60044158804d083e01dc2db90e300ad01661f1896c80af)) (q (ReplayFast.packedGroup 4 0x394a008c0011d49003e0008206800b42440228cfb0003004400780052122000400a80df01e10006005800f2122000400880170036430c8408d1500960b2c6b940118016004400a8001001e001406f8039002600b410890910dee1c8c82286e9204200643868311000604ac0228037021e0b4415c837f009602b465d8859048e0b645808d448033003c848803d03fe008c6d14011801e004c0168211003e002a007c33f00a200040078c6d0125003e008800f002609f400a82af001609fc00e833f00060c6c0eb80eb00310046007801306360cfc028800b042209f48488ffb04fe018c82286e9204200cc0eb82af0006104c39686fb008a0812007c00f002209d430391f512b6003a008c00f0022119c840860321a2256a008c257067e2ba2007c00f002a08ec013400f80020094008846700520c2c01880ab001e04dc096403182ba002c19f825705ca42440238051042200c410d81eb053605340bb813280530094233800f04ae0cfc000800506421fbc13d8043250900460058025067e01441088257000a424427e846705ca003c30185fd0052057401a8f0310d600445ff8030806b13f423787588063072c00290911e0621ac10688a880530cfc02880050642010492b907f014d009e002802901860cfc2c9805104c2084401380308067) (ReplayFast.packedGroup 2 0x70012002c0008003001a00bc0414003800e00ac0cc800b21220004017810f03a2005c008801500250006002844f0002181c8fa895a8003001419f800301be00541578001001e1bf4397832f066d003e000800b01d6003a006c00d00150006000816a802f391401040138002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26149 : (runProg 6 (evenMask 217) (s26149,get4 s26149 0) p26149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h52 h76 h84 h86 h88 h94 h100 h104 h106 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4026,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z991 u24 24),(R Z5131 u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2121,(R Z6211 u82 82),Z2121,Z2121⟩,⟨Z3108,(R Z7053 u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z199 1),Z4378,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1330,(R (R Z5296 u84 84) u106 106),Z1330,Z1330⟩,⟨(R Z2343 u111 111),(R Z6618 u52 52),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3266 63),(R (R Z7190 u82 82) u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z483,(R Z4769 u84 84),Z483,Z483⟩,⟨(R Z1499 u85 85),(R Z5637 u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2594,(R Z6776 u52 52),Z2594,Z2594⟩,⟨Z3517,Z7394,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z728 15),(R Z4966 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),(R Z5955 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u104 Z2902 104),(R (R Z6896 u70 70) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3739,(R Z7686 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4095 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1174,(R Z5176 u106 106),Z1174,Z1174⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z7102 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4522,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R Z5457 u106 106),Z1381,Z1381⟩,⟨(R u112 Z2376 112),(R Z6687 u108 108),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3324,(R (R Z7236 u82 82) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),Z4815,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1549 94),Z5731,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2684,(R Z6816 u118 118),Z2684,Z2684⟩,⟨Z3594,(R Z7575 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z752 79),(R Z5003 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1919,(R Z6023 u118 118),Z1919,Z1919⟩,⟨(R u113 Z2953 113),(R Z6970 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3826,Z7758,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4154,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R Z5236 u84 84),Z1254,Z1254⟩,⟨Z2214,(R (R Z6342 u85 85) u118 118),Z2214,Z2214⟩,⟨(R Z3203 u30 30),Z7133,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4642,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1403,Z5530,Z1403,Z1403⟩,⟨(R u49 Z2514 49),(R Z6723 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z7282 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z590,(R Z4869 u106 106),Z590,Z590⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5795,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2764,(R Z6846 u118 118),Z2764,Z2764⟩,⟨Z3642,(R Z7623 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5036 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1951 104),(R (R Z6083 u70 70) u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3002,(R Z7001 u70 70),Z3002,Z3002⟩,⟨Z3861,(R Z7791 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4230 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1297,(R Z5266 u84 84),Z1297,Z1297⟩,⟨(R u36 Z2262 36),(R Z6551 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3242 63),(R Z7163 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4738 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z5570 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R Z6745 u52 52),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7338 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z682,(R (R Z4922 u76 76) u84 84),Z682,Z682⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5818 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z2841 127),(R (R Z6875 u52 52) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R Z7662 u108 108),Z3697,Z3697⟩⟩,⟨⟨Z935,(R Z5070 u84 84),Z935,Z935⟩,⟨(R Z2029 u111 111),(R Z6150 u108 108),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3056 127),(R Z7033 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3919,(R (R Z7840 u52 52) u118 118),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4046,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1037,Z5146,Z1037,Z1037⟩,⟨(R Z2131 u106 106),(R (R Z6222 u52 52) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3118 u108 108),(R Z7063 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z4398,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R Z5305 u84 84),Z1343,Z1343⟩,⟨Z2353,(R Z6654 u108 108),Z2353,Z2353⟩,⟨(R u63 Z3273 63),(R Z7217 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4775 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1532 94),(R Z5690 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2610 49),(R Z6783 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z7411 u85 85),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4972 u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u36 Z1841 36) u40 40) u52 52),(R Z5970 u85 85),(R (R (R u36 Z1841 36) u40 40) u52 52),(R (R (R u36 Z1841 36) u40 40) u52 52)⟩,⟨Z2912,(R Z6900 u70 70),Z2912,Z2912⟩,⟨Z3746,(R Z7738 u52 52),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4110 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5213 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2149,(R Z6286 u118 118),Z2149,Z2149⟩,⟨(R u127 Z3163 127),Z7108,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4534,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R Z5481 u106 106),Z1390,Z1390⟩,⟨Z2383,(R (R Z6702 u52 52) u118 118),Z2383,Z2383⟩,⟨Z3342,(R (R Z7252 u82 82) u108 108),Z3342,Z3342⟩⟩,⟨⟨(R Z562 u76 76),Z4820,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6821,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3614,Z7589,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),(R Z5010 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1924,(R Z6031 u70 70),Z1924,Z1924⟩,⟨Z2965,(R Z6978 u70 70),Z2965,Z2965⟩,⟨Z3830,(R Z7762 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1262,(R Z5245 u84 84),Z1262,Z1262⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6431 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u94 Z3216 94),(R Z7142 u52 52),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4666 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,Z5536,Z1407,Z1407⟩,⟨(R u49 Z2521 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3432,(R Z7289 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4886 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2777 u22 22),(R Z6854 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3654,(R Z7631 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5041 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6095 u70 70) u118 118),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z3014 u106 106),(R (R Z7013 u52 52) u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3868,(R (R Z7809 u52 52) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4251 u84 84),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1304,(R Z5279 u84 84),Z1304,Z1304⟩,⟨Z2316,(R Z6562 u118 118),Z2316,Z2316⟩,⟨(R u127 Z3249 127),(R Z7167 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4743 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1443 u76 76),Z5584,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2540 113),(R (R Z6749 u82 82) u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7354,Z3488,Z3488⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4926 u76 76) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1763 u106 106),(R Z5841 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2850 127),(R Z6879 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R Z7673 u108 108),Z3704,Z3704⟩⟩,⟨⟨Z943,Z5093,Z943,Z943⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6159 u52 52),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3063 127),(R Z7037 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3963,(R Z7845 u108 108),Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4066 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z5159,Z1129,Z1129⟩,⟨Z2137,(R Z6234 u85 85),Z2137,Z2137⟩,⟨(R Z3122 u108 108),(R Z7069 u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z258,Z4422,Z258,Z258⟩,⟨Z1364,(R Z5312 u84 84),Z1364,Z1364⟩,⟨Z2357,(R Z6663 u52 52),Z2357,Z2357⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7225 u82 82) u118 118),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4781 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5720,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2624 113),Z6806,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3566,(R (R Z7429 u85 85) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),(R Z4980 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,Z5995,Z1873,Z1873⟩,⟨(R u49 Z2926 49),(R (R (R Z6914 u52 52) u70 70) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3765,(R Z7743 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4121 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5223 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2153,(R Z6302 u85 85),Z2153,Z2153⟩,⟨Z3175,(R Z7113 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),(R Z4594 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R Z5492 u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6710 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7256 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z579,Z4827,Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5744,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6826 u52 52),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3618,Z7596,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z764 15),(R Z5024 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,(R Z6050 u70 70),Z1932,Z1932⟩,⟨Z2980,(R Z6992 u70 70),Z2980,Z2980⟩,⟨Z3845,(R (R Z7766 u52 52) u118 118),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z113,(R Z4206 u84 84),Z113,Z113⟩,⟨Z1285,(R (R Z5251 u84 84) u106 106),Z1285,Z1285⟩,⟨(R u36 Z2244 36),Z6455,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3232 63),(R Z7149 u52 52),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4698,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1411,Z5541,Z1411,Z1411⟩,⟨(R u113 Z2527 113),Z6735,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R Z7294 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z647 79),(R Z4906 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5806,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2811 63),(R Z6860 u52 52),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3666,Z7646,Z3666,Z3666⟩⟩,⟨⟨(R Z887 u22 22),(R Z5058 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2001 u40 40),(R Z6103 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,(R Z7023 u70 70),Z3018,Z3018⟩,⟨Z3877,(R (R Z7815 u52 52) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4326,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1314 u30 30),(R Z5284 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2326,Z6571,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7172 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z466,(R Z4748 u76 76),Z466,Z466⟩,⟨Z1447,Z5599,Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R Z6755 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z7365 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4931 u76 76) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1785,(R Z5851 u106 106),Z1785,Z1785⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6883 u118 118),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3718,(R Z7678 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R Z965 u84 84),(R Z5108 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z6175 u82 82) u85 85),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R Z3093 u52 52),(R Z7043 u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩,⟨Z3990,(R (R Z7849 u52 52) u118 118),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),Z5164,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2141,Z6255,Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z7095,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4466,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1371,Z5429,Z1371,Z1371⟩,⟨Z2367,(R (R Z6679 u52 52) u108 108),Z2367,Z2367⟩,⟨Z3317,(R Z7230 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),Z4804,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1542 94),(R Z5725 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2635 113),Z6812,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,(R Z7464 u85 85),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z747 79),(R Z4988 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R Z6011 u108 108),Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R (R Z6929 u52 52) u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3813,Z7747,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R (R Z5228 u84 84) u106 106),Z1236,Z1236⟩,⟨Z2157,(R (R Z6330 u85 85) u108 108),Z2157,Z2157⟩,⟨Z3198,Z7117,Z3198,Z3198⟩⟩,⟨⟨Z353,(R Z4622 u106 106),Z353,Z353⟩,⟨Z1399,(R Z5514 u106 106),Z1399,Z1399⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6715 u70 70),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3394,(R (R Z7269 u52 52) u82 82),Z3394,Z3394⟩⟩,⟨⟨Z586,Z4856,Z586,Z586⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5789 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),Z6842,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7609 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5029 u76 76) u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1942,(R Z6067 u70 70),Z1942,Z1942⟩,⟨Z2987,(R Z6997 u70 70),Z2987,Z2987⟩,⟨Z3854,(R Z7784 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4218 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1290,(R (R Z5261 u84 84) u106 106),Z1290,Z1290⟩,⟨Z2252,Z6535,Z2252,Z2252⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4733 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1415,Z5563,Z1415,Z1415⟩,⟨(R u113 Z2531 113),Z6740,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z7320,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4914 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R u63 Z2826 63),Z6870,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,(R Z7650 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z922,(R Z5064 u84 84),Z922,Z922⟩,⟨(R u104 Z2007 104),Z6131,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3881,(R (R Z7834 u52 52) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4358,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u94 Z1321 94),(R Z5290 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2330,(R Z6595 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3261 127),(R (R Z7185 u52 52) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z475,Z4754,Z475,Z475⟩,⟨(R Z1471 u30 30),Z5607,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2569 113),(R Z6760 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,Z7387,Z3506,Z3506⟩⟩,⟨⟨(R u94 Z716 94),(R Z4952 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1814 u100 100),Z5891,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6889 u70 70),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3729,(R Z7682 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z972,Z5116,Z972,Z972⟩,⟨Z2105,(R Z6195 u82 82),Z2105,Z2105⟩,⟨(R Z3097 u52 52),(R Z7049 u82 82),(R Z3097 u52 52),(R Z3097 u52 52)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z993 u24 24) u52 52),Z5139,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2122,(R (R Z6214 u82 82) u108 108),Z2122,Z2122⟩,⟨Z3110,Z7055,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z200 1),Z4386,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1333 94),(R (R Z5297 u84 84) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2344 u111 111),(R Z6619 u52 52),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3268 63),(R (R (R Z7199 u52 52) u82 82) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z484,(R Z4770 u84 84),Z484,Z484⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5654,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2607 49),(R Z6777 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3524,(R (R Z7395 u52 52) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z730 15),(R Z4968 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1827 36),Z5958,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u88 Z2903 88),(R Z6897 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3741,(R Z7687 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4096 u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1181 u85 85),(R Z5177 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2146,(R Z6274 u108 108),Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7104 u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4526 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,Z5473,Z1382,Z1382⟩,⟨(R u112 Z2377 112),(R Z6690 u52 52),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,(R Z7237 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),Z4817,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5732 u106 106),Z1553,Z1553⟩,⟨(R Z2694 u100 100),Z6817,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3595,(R Z7576 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5005 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,Z6026,Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z6972 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3827,(R Z7759 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1257,(R Z5238 u84 84),Z1257,Z1257⟩,⟨Z2229,Z6410,Z2229,Z2229⟩,⟨Z3209,(R Z7134 u52 52),Z3209,Z3209⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4646,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,Z5533,Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R (R Z6726 u70 70) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R (R Z7284 u52 52) u82 82) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z591,Z4871,Z591,Z591⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5796 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2767,Z6847,Z2767,Z2767⟩,⟨Z3649,(R Z7626 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5037 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1952 104),(R Z6087 u70 70),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3004,(R (R Z7006 u52 52) u70 70),Z3004,Z3004⟩,⟨Z3863,(R (R Z7794 u52 52) u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4242 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1298,(R Z5267 u84 84),Z1298,Z1298⟩,⟨(R Z2265 u48 48),Z6555,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u63 Z3244 63),(R (R Z7164 u52 52) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4739 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,(R Z5571 u106 106),Z1427,Z1427⟩,⟨(R u113 Z2536 113),(R Z6746 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z7340 u52 52),Z3462,Z3462⟩⟩,⟨⟨Z689,(R (R Z4923 u76 76) u84 84),Z689,Z689⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5820 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u127 Z2846 127),(R (R Z6876 u108 108) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R Z7664 u52 52),Z3699,Z3699⟩⟩,⟨⟨Z936,(R Z5071 u84 84),Z936,Z936⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6151 u108 108),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u127 Z3057 127),(R (R (R Z7034 u52 52) u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3923,(R Z7841 u52 52),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4050 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R (R Z6223 u52 52) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3119,(R Z7065 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z233 65),Z4402,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z5306 u84 84),Z1355,Z1355⟩,⟨Z2354,(R Z6655 u108 108),Z2354,Z2354⟩,⟨(R u127 Z3291 127),(R Z7218 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4776 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5717,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2621 113),(R (R Z6788 u85 85) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R (R Z7420 u52 52) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z737 15),(R Z4976 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u52 52),Z5978,(R (R (R u36 Z1843 36) u40 40) u52 52),(R (R (R u36 Z1843 36) u40 40) u52 52)⟩,⟨(R u49 Z2914 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3749,(R Z7739 u118 118),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z35,(R Z4114 u76 76),Z35,Z35⟩,⟨(R u88 Z1216 88),(R (R Z5215 u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2150,Z6290,Z2150,Z2150⟩,⟨(R u127 Z3164 127),Z7109,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4542,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R Z5488 u106 106),Z1392,Z1392⟩,⟨(R u112 Z2388 112),(R (R Z6703 u52 52) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R Z7253 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z567,Z4823,Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6823,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3615,(R Z7592 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),(R Z5011 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,(R (R Z6034 u70 70) u82 82),Z1929,Z1929⟩,⟨Z2976,(R (R Z6979 u52 52) u70 70),Z2976,Z2976⟩,⟨Z3831,(R Z7763 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4198 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1264,(R Z5246 u84 84),Z1264,Z1264⟩,⟨(R (R Z2238 u108 108) u111 111),Z6435,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u94 Z3219 94),Z7144,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4668 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1408,Z5537,Z1408,Z1408⟩,⟨(R u49 Z2524 49),(R Z6730 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,(R (R (R Z7290 u52 52) u82 82) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z634 15),(R Z4888 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2778 u22 22),Z6855,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3656,(R Z7632 u118 118),Z3656,Z3656⟩⟩,⟨⟨Z878,(R Z5045 u76 76),Z878,Z878⟩,⟨Z1977,(R Z6098 u70 70),Z1977,Z1977⟩,⟨(R Z3015 u106 106),(R (R Z7014 u70 70) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3873,(R (R Z7810 u108 108) u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z149,Z4314,Z149,Z149⟩,⟨Z1308,(R Z5280 u84 84),Z1308,Z1308⟩,⟨Z2318,(R Z6563 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z7169,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,(R (R Z4744 u76 76) u106 106),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u84 84),Z5585,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2541,(R Z6751 u82 82),Z2541,Z2541⟩,⟨Z3489,(R Z7357 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4928 u76 76) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,(R Z5844 u106 106),Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z6880,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,Z7674,Z3706,Z3706⟩⟩,⟨⟨Z960,(R Z5095 u106 106),Z960,Z960⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6162 u118 118),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z3071,(R (R Z7038 u82 82) u85 85),Z3071,Z3071⟩,⟨(R Z3974 u76 76),(R (R (R Z7846 u52 52) u108 108) u118 118),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4070 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨Z2138,Z6242,Z2138,Z2138⟩,⟨(R Z3123 u108 108),(R Z7070 u85 85),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z262,Z4426,Z262,Z262⟩,⟨Z1366,Z5418,Z1366,Z1366⟩,⟨Z2358,(R Z6674 u108 108),Z2358,Z2358⟩,⟨(R u127 Z3297 127),(R Z7226 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4782 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1539 94),Z5722,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2632 113),Z6808,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R Z7430 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R Z4982 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z5999,Z1892,Z1892⟩,⟨(R u49 Z2927 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3773,Z7744,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4122 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5224 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2154,(R Z6310 u85 85),Z2154,Z2154⟩,⟨Z3177,Z7114,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4598,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1396,(R Z5493 u106 106),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6711 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R (R Z7260 u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z580,Z4829,Z580,Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5750,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6827 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z7600 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R Z5026 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,(R Z6054 u70 70),Z1933,Z1933⟩,⟨Z2981,(R Z6993 u70 70),Z2981,Z2981⟩,⟨Z3847,(R Z7767 u52 52),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4210 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1286,(R Z5255 u84 84),Z1286,Z1286⟩,⟨Z2246,(R Z6474 u108 108),Z2246,Z2246⟩,⟨(R u63 Z3233 63),(R Z7150 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4706,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5552 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2528 113),Z6736,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3439,(R Z7295 u85 85),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z648 79),(R Z4907 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5808,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6861 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R Z7647 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z888,(R Z5059 u84 84),Z888,Z888⟩,⟨(R Z2002 u40 40),Z6106,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),(R (R Z7024 u52 52) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3878,(R Z7816 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4334,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u94 Z1315 94),(R (R Z5285 u84 84) u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2327,Z6579,Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z471,(R Z4749 u76 76),Z471,Z471⟩,⟨Z1464,(R Z5601 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R Z6756 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7371,Z3496,Z3496⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4934 u76 76) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1791,Z5860,Z1791,Z1791⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z6884 u70 70) u82 82),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3719,(R (R Z7679 u52 52) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R Z966 u84 84),Z5112,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R Z6182 u82 82),Z2083,Z2083⟩,⟨Z3094,(R Z7044 u82 82),Z3094,Z3094⟩,⟨Z3994,(R Z7850 u52 52),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4088 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),(R Z5165 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2142,Z6258,Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1375,Z5430,Z1375,Z1375⟩,⟨Z2368,(R (R Z6682 u108 108) u118 118),Z2368,Z2368⟩,⟨Z3318,(R (R Z7233 u82 82) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z530 15),(R Z4806 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5727,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2636 113),(R Z6813 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R (R Z7487 u52 52) u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R Z4989 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R Z6018 u52 52),Z1897,Z1897⟩,⟨(R u113 Z2946 113),(R Z6931 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3814,(R Z7754 u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1241,(R Z5232 u84 84),Z1241,Z1241⟩,⟨Z2189,(R Z6335 u85 85),Z2189,Z2189⟩,⟨(R Z3200 u30 30),Z7129,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z354,Z4626,Z354,Z354⟩,⟨Z1400,Z5519,Z1400,Z1400⟩,⟨(R u112 Z2496 112),(R Z6718 u70 70),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3395,(R (R Z7278 u82 82) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z587,Z4857,Z587,Z587⟩,⟨(R Z1629 u30 30),Z5790,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2743 113),(R Z6843 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,Z7611,Z3637,Z3637⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5030 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1943,(R Z6071 u70 70),Z1943,Z1943⟩,⟨Z2989,(R (R Z6998 u52 52) u70 70),Z2989,Z2989⟩,⟨Z3858,(R (R Z7788 u52 52) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4219 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1291,(R Z5262 u84 84),Z1291,Z1291⟩,⟨(R u36 Z2256 36),Z6539,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3238 63),(R Z7160 u52 52),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4734 u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1416,Z5564,Z1416,Z1416⟩,⟨(R u113 Z2532 113),Z6742,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z7330 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z669,(R Z4915 u76 76),Z669,Z669⟩,⟨(R u36 Z1723 36),Z5815,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 Z2834 127),(R Z6871 u52 52),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3683,Z7651,Z3683,Z3683⟩⟩,⟨⟨Z923,(R Z5065 u84 84),Z923,Z923⟩,⟨(R u104 Z2009 104),Z6135,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3885,(R (R Z7835 u108 108) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4366,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1324,(R (R Z5292 u84 84) u106 106),Z1324,Z1324⟩,⟨Z2331,Z6607,Z2331,Z2331⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7186 u82 82) u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z476,Z4757,Z476,Z476⟩,⟨(R u94 Z1479 94),(R Z5618 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2570 113),(R (R Z6761 u52 52) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3510,(R (R Z7389 u52 52) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R Z719 u70 70),(R Z4957 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1815 u100 100),Z5915,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 Z2891 104),(R Z6891 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3733,(R Z7683 u118 118),Z3733,Z3733⟩⟩,⟨⟨Z973,Z5118,Z973,Z973⟩,⟨Z2107,(R Z6202 u82 82),Z2107,Z2107⟩,⟨Z3099,(R (R Z7050 u52 52) u82 82),Z3099,Z3099⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4038,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5141 u106 106),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2128,(R (R Z6215 u82 82) u108 108),Z2128,Z2128⟩,⟨Z3112,Z7056,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z201 1),Z4390,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1338 u82 82),(R Z5300 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2345 u111 111),(R Z6623 u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3269 63),(R (R Z7201 u82 82) u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z491,(R Z4772 u84 84),Z491,Z491⟩,⟨(R u94 Z1530 94),(R Z5656 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2608 49),Z6778,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3525,(R Z7396 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z731 15),(R Z4970 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1833 36),(R Z5962 u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6898 u52 52) u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3742,Z7733,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4098 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5181,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2147,Z6278,Z2147,Z2147⟩,⟨(R u127 Z3154 127),(R Z7105 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4527 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1388,(R Z5474 u106 106),Z1388,Z1388⟩,⟨(R u112 Z2378 112),(R Z6691 u52 52),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3326,(R Z7248 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z556 79),Z4818,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2695 u84 84),Z6819,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3596,Z7577,Z3596,Z3596⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5006 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1922,Z6027,Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R Z6974 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3828,(R (R Z7760 u52 52) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4178,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1259,(R (R Z5240 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2230,Z6411,Z2230,Z2230⟩,⟨(R u94 Z3210 94),(R Z7135 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4650 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1405,Z5534,Z1405,Z1405⟩,⟨(R u49 Z2516 49),(R Z6727 u70 70),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3418,(R (R Z7286 u82 82) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z619 15),Z4875,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1649 88),(R Z5797 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2775 u22 22),Z6850,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R Z7627 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5039 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,(R (R Z6090 u52 52) u70 70),Z1955,Z1955⟩,⟨(R Z3012 u106 106),(R (R Z7011 u70 70) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3864,(R Z7795 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R Z4246 u84 84),Z141,Z141⟩,⟨Z1302,(R Z5277 u84 84),Z1302,Z1302⟩,⟨Z2295,(R Z6558 u52 52),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4740 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5575,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),Z6747,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7341 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4924 u76 76) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1761 u100 100),Z5829,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6877 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R Z7665 u118 118),Z3701,Z3701⟩⟩,⟨⟨Z938,(R Z5072 u84 84),Z938,Z938⟩,⟨(R u104 Z2059 104),Z6155,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3061 127),(R (R Z7035 u52 52) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3931,(R Z7842 u118 118),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4054 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1046 u22 22),Z5157,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),(R (R Z6226 u82 82) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3120 u108 108),(R Z7066 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z238 65),Z4410,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,(R Z5310 u84 84),Z1356,Z1356⟩,⟨Z2355,Z6659,Z2355,Z2355⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7222 u82 82) u108 108),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4777 u84 84) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5718 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2622 113),(R (R Z6790 u52 52) u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,(R Z7422 u85 85),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z739 15),(R Z4977 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),Z5982,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R u49 Z2920 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,Z7740,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4116 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1217 88),(R Z5220 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2151,Z6291,Z2151,Z2151⟩,⟨(R u127 Z3165 127),Z7110,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4546,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R Z5489 u106 106),Z1393,Z1393⟩,⟨(R u112 Z2389 112),(R Z6706 u52 52),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,(R (R Z7254 u52 52) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z573,Z4824,Z573,Z573⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5740,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6824 u108 108),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3616,Z7593,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R Z5021 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,(R Z6038 u70 70),Z1930,Z1930⟩,⟨Z2977,(R (R Z6980 u70 70) u118 118),Z2977,Z2977⟩,⟨Z3832,(R Z7764 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4199 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1282,(R Z5247 u84 84),Z1282,Z1282⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6438 u52 52),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u94 Z3222 94),Z7146,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4670 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1409,Z5539,Z1409,Z1409⟩,⟨(R u113 Z2525 113),(R Z6731 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R (R Z7291 u52 52) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z645 79),Z4892,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5802,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2779 u22 22),Z6857,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3661,Z7643,Z3661,Z3661⟩⟩,⟨⟨(R Z885 u22 22),(R Z5054 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1998 u40 40),(R Z6099 u70 70),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3016 u106 106),(R Z7015 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3874,(R Z7812 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z158,Z4318,Z158,Z158⟩,⟨(R Z1309 u30 30),(R Z5282 u84 84),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2319,Z6566,Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R (R Z7170 u52 52) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z463,(R Z4745 u76 76),Z463,Z463⟩,⟨(R (R Z1445 u76 76) u84 84),Z5586,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),(R Z6752 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7359 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4929 u76 76) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u36 Z1770 36),(R Z5846 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2855,(R (R Z6881 u52 52) u118 118),Z2855,Z2855⟩,⟨Z3710,(R Z7675 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z961,Z5104,Z961,Z961⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6163 u118 118),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3087,(R Z7040 u82 82),Z3087,Z3087⟩,⟨Z3978,(R (R Z7847 u52 52) u108 108),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,Z5162,Z1142,Z1142⟩,⟨Z2139,Z6246,Z2139,Z2139⟩,⟨Z3124,(R (R Z7079 u52 52) u85 85),Z3124,Z3124⟩⟩,⟨⟨(R Z268 u22 22),(R Z4442 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1369,Z5423,Z1369,Z1369⟩,⟨Z2365,(R Z6675 u108 108),Z2365,Z2365⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7228 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z512,(R Z4783 u84 84),Z512,Z512⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5723,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2633 113),Z6809,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R (R Z7431 u52 52) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4984 u76 76) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,(R Z6009 u108 108),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R Z6919 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R Z7745 u52 52),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5226 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,(R Z6311 u85 85),Z2155,Z2155⟩,⟨Z3188,(R Z7115 u52 52),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z346 79),Z4610,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,Z5509,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6713 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R (R Z7262 u52 52) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z581,Z4850,Z581,Z581⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6828,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z786 79),(R Z5027 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R Z6062 u70 70),Z1934,Z1934⟩,⟨Z2984,(R Z6995 u70 70),Z2984,Z2984⟩,⟨Z3848,(R Z7768 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4211 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1287,(R Z5259 u84 84),Z1287,Z1287⟩,⟨(R u36 Z2250 36),(R Z6482 u52 52),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3234 63),Z7151,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4722,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,Z5557,Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z6738,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R (R Z7304 u52 52) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z657 79),(R Z4910 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5809,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6862,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3671,Z7648,Z3671,Z3671⟩⟩,⟨⟨(R Z889 u22 22),(R Z5060 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2004 104),(R Z6111 u85 85),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),(R Z7026 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3879,(R Z7817 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z162,(R Z4342 u106 106),Z162,Z162⟩,⟨Z1318,(R Z5287 u84 84),Z1318,Z1318⟩,⟨Z2328,(R Z6583 u108 108),Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R Z7175 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z472,(R Z4750 u76 76),Z472,Z472⟩,⟨Z1465,Z5605,Z1465,Z1465⟩,⟨(R u49 Z2550 49),(R Z6758 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7374 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4935 u76 76) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1812 u100 100),Z5872,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6885 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3724,(R (R Z7680 u108 108) u118 118),Z3724,Z3724⟩⟩,⟨⟨(R Z967 u84 84),Z5113,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2084,(R Z6186 u82 82),Z2084,Z2084⟩,⟨(R Z3095 u52 52),(R Z7047 u82 82),(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨Z3998,(R Z7851 u118 118),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4090 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),(R Z5173 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2143,Z6262,Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z7098,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4502,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1376,(R Z5436 u106 106),Z1376,Z1376⟩,⟨(R Z2369 u48 48),(R (R Z6683 u108 108) u118 118),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3321,(R Z7234 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z531 15),Z4813,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5729,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2645,Z6814,Z2645,Z2645⟩,⟨Z3591,Z7568,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R Z4990 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R Z6019 u52 52),Z1899,Z1899⟩,⟨(R u113 Z2947 113),(R Z6959 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3817,Z7755,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,(R Z5233 u84 84),Z1242,Z1242⟩,⟨Z2191,(R (R Z6338 u52 52) u85 85),Z2191,Z2191⟩,⟨(R Z3201 u30 30),Z7131,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z364,Z4630,Z364,Z364⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z6719 u70 70),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3397,(R Z7279 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z588,Z4858,Z588,Z588⟩,⟨(R (R Z1630 u24 24) u30 30),Z5791,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6844,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3639,(R Z7620 u52 52),Z3639,Z3639⟩⟩,⟨⟨Z811,(R Z5031 u76 76),Z811,Z811⟩,⟨Z1944,(R Z6078 u70 70),Z1944,Z1944⟩,⟨Z2990,(R (R Z6999 u70 70) u118 118),Z2990,Z2990⟩,⟨Z3859,(R (R Z7789 u108 108) u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4222 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1292,(R Z5263 u84 84),Z1292,Z1292⟩,⟨(R u36 Z2257 36),Z6546,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3239 63),(R Z7161 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4736 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,(R Z5566 u106 106),Z1420,Z1420⟩,⟨(R u113 Z2533 113),(R Z6743 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z7331,Z3456,Z3456⟩⟩,⟨⟨Z671,(R Z4918 u76 76),Z671,Z671⟩,⟨Z1737,Z5816,Z1737,Z1737⟩,⟨(R u127 Z2837 127),Z6873,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R Z7655 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z924,(R (R Z5066 u84 84) u106 106),Z924,Z924⟩,⟨(R u104 Z2010 104),Z6139,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),(R (R Z7031 u52 52) u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3886,(R Z7836 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4370,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u94 Z1326 94),(R (R Z5293 u84 84) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2338,(R Z6611 u108 108),Z2338,Z2338⟩,⟨Z3264,(R Z7187 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z478,Z4759,Z478,Z478⟩,⟨(R u94 Z1480 94),Z5622,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2575 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3512,(R Z7391 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4959 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R Z5935 u108 108),Z1817,Z1817⟩,⟨(R u88 Z2892 88),(R Z6893 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3735,Z7684,Z3735,Z3735⟩⟩,⟨⟨Z978,(R Z5120 u106 106),Z978,Z978⟩,⟨Z2108,(R Z6203 u82 82),Z2108,Z2108⟩,⟨Z3101,(R (R Z7051 u82 82) u118 118),Z3101,Z3101⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4042,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z996 u24 24) u52 52),Z5145,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R Z2130 u106 106),(R Z6219 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3115,Z7058,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z207 1),(R Z4394 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1341,(R Z5304 u84 84),Z1341,Z1341⟩,⟨Z2348,Z6627,Z2348,Z2348⟩,⟨(R u63 Z3271 63),(R Z7215 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z502,(R Z4773 u84 84),Z502,Z502⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5678,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2609 49),(R Z6781 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,(R Z7397 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z732 15),(R Z4971 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),Z5966,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6899 u70 70) u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3745,(R Z7736 u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4100 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5186,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2148,(R Z6282 u52 52),Z2148,Z2148⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4530,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1389,Z5478,Z1389,Z1389⟩,⟨Z2382,(R Z6695 u118 118),Z2382,Z2382⟩,⟨Z3328,(R Z7251 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),(R Z4819 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5735 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6820,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3613,Z7588,Z3613,Z3613⟩⟩,⟨⟨Z758,(R Z5009 u76 76),Z758,Z758⟩,⟨Z1923,(R Z6030 u70 70),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R (R Z7761 u108 108) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4187,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1260,(R Z5244 u84 84),Z1260,Z1260⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6430 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u94 Z3213 94),Z7136,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4652 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1406,(R Z5535 u106 106),Z1406,Z1406⟩,⟨(R u49 Z2518 49),(R (R Z6728 u52 52) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R (R Z7287 u52 52) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),Z4878,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),(R Z5799 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2776 u22 22),(R Z6853 u52 52),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3652,Z7629,Z3652,Z3652⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5040 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1961 104),(R (R Z6091 u52 52) u70 70),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3013,(R Z7012 u70 70),Z3013,Z3013⟩,⟨Z3866,(R Z7803 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z146,(R Z4250 u84 84),Z146,Z146⟩,⟨Z1303,(R (R Z5278 u84 84) u106 106),Z1303,Z1303⟩,⟨Z2300,(R Z6559 u52 52),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7166 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4742 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),Z5579,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2538 113),(R Z6748 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z7342,Z3465,Z3465⟩⟩,⟨⟨Z693,(R (R Z4925 u76 76) u84 84),Z693,Z693⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5840 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u127 Z2849 127),(R Z6878 u52 52),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z7666,Z3703,Z3703⟩⟩,⟨⟨Z941,Z5088,Z941,Z941⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6158 u52 52),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3062 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3943,(R (R Z7843 u52 52) u108 108),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4062 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R Z5158 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,(R Z6231 u82 82),Z2135,Z2135⟩,⟨(R Z3121 u108 108),Z7067,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z249,Z4418,Z249,Z249⟩,⟨Z1361,(R Z5311 u84 84),Z1361,Z1361⟩,⟨Z2356,(R Z6662 u52 52),Z2356,Z2356⟩,⟨(R u127 Z3295 127),(R (R Z7224 u52 52) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4778 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),Z5719,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2623 113),(R Z6792 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3559,(R Z7424 u85 85),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z741 15),(R Z4978 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,Z7742,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4118 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5222 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2152,(R Z6298 u85 85),Z2152,Z2152⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4550,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5491 u106 106),Z1394,Z1394⟩,⟨(R Z2399 u106 106),(R Z6707 u52 52),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3375,(R (R Z7255 u82 82) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z577,Z4825,Z577,Z577⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5742,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),Z6825,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3617,(R Z7594 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5022 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,(R (R Z6042 u70 70) u85 85),Z1931,Z1931⟩,⟨Z2978,(R Z6981 u70 70),Z2978,Z2978⟩,⟨Z3842,Z7765,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4202 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1283,(R Z5249 u84 84),Z1283,Z1283⟩,⟨(R Z2241 u111 111),Z6454,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3224 u118 118),(R Z7147 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z406,Z4686,Z406,Z406⟩,⟨Z1410,Z5540,Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z6733 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3436,(R (R Z7292 u82 82) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4904 u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5804,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z6858 u108 108),Z2806,Z2806⟩,⟨Z3665,Z7644,Z3665,Z3665⟩⟩,⟨⟨(R Z886 u22 22),(R Z5056 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1999 u40 40),(R Z6102 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3017 u106 106),(R (R Z7022 u70 70) u108 108),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3875,(R Z7813 u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4322,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1311 u30 30),(R Z5283 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2321,Z6567,Z2321,Z2321⟩,⟨(R u127 Z3253 127),(R Z7171 u52 52),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z465,(R Z4746 u76 76),Z465,Z465⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5591 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2547 49),(R Z6754 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7361,Z3493,Z3493⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1782,(R Z5850 u106 106),Z1782,Z1782⟩,⟨Z2859,(R Z6882 u52 52),Z2859,Z2859⟩,⟨Z3716,Z7677,Z3716,Z3716⟩⟩,⟨⟨(R Z964 u84 84),Z5106,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6170 u82 82),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R Z3092 u52 52),(R Z7041 u82 82),(R Z3092 u52 52),(R Z3092 u52 52)⟩,⟨(R Z3982 u84 84),(R (R Z7848 u108 108) u118 118),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4078 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),Z5163,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,Z6254,Z2140,Z2140⟩,⟨(R u63 Z3126 63),(R Z7081 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4458,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1370,(R Z5424 u106 106),Z1370,Z1370⟩,⟨Z2366,(R (R Z6678 u52 52) u108 108),Z2366,Z2366⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7229 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4799,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5724,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2634 113),Z6810,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7433 u85 85),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),(R Z4985 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,(R Z6010 u108 108),Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z6920 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3810,(R Z7746 u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4130,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z5227 u84 84),Z1235,Z1235⟩,⟨Z2156,(R Z6319 u85 85),Z2156,Z2156⟩,⟨Z3194,(R Z7116 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z349,Z4614,Z349,Z349⟩,⟨Z1398,Z5510,Z1398,Z1398⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R Z6714 u70 70) u82 82),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3393,(R Z7264 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z585,(R Z4852 u106 106),Z585,Z585⟩,⟨(R (R Z1627 u24 24) u30 30),Z5752,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),Z6840,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R Z7607 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5028 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1941,(R Z6063 u70 70),Z1941,Z1941⟩,⟨Z2986,(R (R Z6996 u70 70) u108 108),Z2986,Z2986⟩,⟨Z3849,(R Z7782 u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4217 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1288,(R Z5260 u84 84),Z1288,Z1288⟩,⟨(R u36 Z2251 36),(R Z6486 u118 118),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3235 63),(R Z7158 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4726,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,(R Z5559 u106 106),Z1414,Z1414⟩,⟨(R u113 Z2530 113),Z6739,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7306 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),(R Z4912 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5810,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),(R Z6869 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,(R Z7649 u52 52),Z3680,Z3680⟩⟩,⟨⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨(R u104 Z2006 104),Z6130,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7028 u52 52) u70 70) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3880,(R Z7833 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4350,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1320 94),(R Z5289 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2329,(R Z6590 u52 52),Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R Z7176 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z474,(R Z4751 u84 84),Z474,Z474⟩,⟨(R Z1470 u30 30),Z5606,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,Z7376,Z3500,Z3500⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4936 u76 76) u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1813 u100 100),(R Z5879 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6888 u70 70),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3726,(R Z7681 u108 108),Z3726,Z3726⟩⟩,⟨⟨Z969,Z5114,Z969,Z969⟩,⟨Z2104,(R Z6194 u82 82),Z2104,Z2104⟩,⟨(R Z3096 u52 52),(R (R Z7048 u82 82) u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨Z4002,(R (R Z7852 u52 52) u118 118),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4094 u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1165 88),(R Z5175 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2144,Z6263,Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z7101,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4518,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1377,Z5455,Z1377,Z1377⟩,⟨(R Z2370 u48 48),(R Z6686 u108 108),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3323,(R (R Z7235 u52 52) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z550 79),Z4814,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5730,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2678,(R Z6815 u52 52),Z2678,Z2678⟩,⟨Z3593,(R Z7573 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z751 79),(R Z4993 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,(R Z6022 u118 118),Z1918,Z1918⟩,⟨(R u113 Z2952 113),(R (R Z6968 u52 52) u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3823,(R Z7757 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1247,(R Z5234 u84 84),Z1247,Z1247⟩,⟨Z2212,(R (R Z6339 u52 52) u85 85),Z2212,Z2212⟩,⟨(R Z3202 u30 30),(R Z7132 u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),Z4638,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1402,(R Z5525 u106 106),Z1402,Z1402⟩,⟨(R u49 Z2510 49),(R Z6721 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R (R Z7280 u52 52) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z589,Z4868,Z589,Z589⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5793,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2755,(R Z6845 u52 52),Z2755,Z2755⟩,⟨Z3641,Z7622,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1946 u40 40),(R (R Z6082 u70 70) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2992,(R Z7000 u70 70),Z2992,Z2992⟩,⟨Z3860,(R Z7790 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4226 u84 84) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1296,(R Z5265 u84 84),Z1296,Z1296⟩,⟨Z2258,Z6547,Z2258,Z2258⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4737 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,(R Z5569 u106 106),Z1421,Z1421⟩,⟨(R u113 Z2534 113),Z6744,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩,⟨⟨Z676,(R Z4919 u76 76),Z676,Z676⟩,⟨Z1757,(R Z5817 u106 106),Z1757,Z1757⟩,⟨(R u127 Z2840 127),(R Z6874 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3688,(R Z7657 u52 52),Z3688,Z3688⟩⟩,⟨⟨Z934,(R Z5068 u84 84),Z934,Z934⟩,⟨(R u104 Z2013 104),Z6147,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3899 u76 76),Z7839,(R Z3899 u76 76),(R Z3899 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4371,Z194,Z194⟩,⟨(R u94 Z1327 94),(R (R Z5295 u84 84) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2342 u111 111),Z6615,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3265 63),(R (R Z7189 u82 82) u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z480,(R Z4761 u106 106),Z480,Z480⟩,⟨Z1492,(R Z5635 u106 106),Z1492,Z1492⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6763 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3514,(R Z7392 u52 52),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z727 15),(R Z4960 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1820 36),(R Z5954 u70 70),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6895 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3737,(R (R Z7685 u52 52) u118 118),Z3737,Z3737⟩⟩,⟨⟨Z984,Z5129,Z984,Z984⟩,⟨Z2109,(R Z6210 u82 82),Z2109,Z2109⟩,⟨Z3106,(R Z7052 u82 82),Z3106,Z3106⟩,(R Z4022 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26149 ok26149)
