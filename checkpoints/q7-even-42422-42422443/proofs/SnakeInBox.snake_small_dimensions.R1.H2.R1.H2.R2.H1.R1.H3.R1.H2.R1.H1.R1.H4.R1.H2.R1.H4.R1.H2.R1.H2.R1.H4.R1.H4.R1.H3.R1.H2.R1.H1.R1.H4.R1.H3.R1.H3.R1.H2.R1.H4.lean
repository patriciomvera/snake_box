import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s29907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297789153296) (lf 57349) (lf 57349)) (node (lf 4362346525) (lf 1135020364117164076) (lf 4362346525) (lf 4362346525)) (node (lf 1513271053890756686) (lf 122610311200816) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577781943) (lf 936857579513495600) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 1134986279256424464) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 8855364996966898057270) (lf 131403384938639) (lf 131403384938639)) (node (lf 16980353243) (lf 1004423677142073424) (lf 16980353243) (lf 16980353243)) (lf 2023615)) (node (node (lf 82209907429036952849072136) (lf 100059182366744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120705081) (lf 9298239996915272777818) (lf 8120705081) (lf 8120705081)) (node (lf 16577798375) (lf 7231790286609372577804) (lf 16577798375) (lf 16577798375)) (lf 3326247)) (node (node (lf 3959644179) (lf 8855274910680699322396) (lf 3959644179) (lf 3959644179)) (node (lf 12027736546106338197510) (lf 860278798225293332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 9002947938064399990804) (lf 16175194287) (lf 16175194287)) (lf 3490135))) (node (node (node (lf 1204359) (lf 107214061436974) (lf 1204359) (lf 1204359)) (node (lf 1867908) (lf 7600878309163263246382) (lf 1867908) (lf 1867908)) (node (lf 14698569875) (lf 1062954527366152242) (lf 14698569875) (lf 14698569875)) (node (lf 16980599027) (lf 1098999263142838320) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 819734303461523472) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333678124) (lf 1080966173204283450) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12986944728738600452128) (lf 1099008064269221996) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17249050817)) (node (node (lf 5570224147) (lf 95665565057048) (lf 5570224147) (lf 5570224147)) (node (lf 16845856939) (lf 860268901815189512) (lf 16845856939) (lf 16845856939)) (node (lf 1908967) (lf 1044912086343614476) (lf 1908967) (lf 1908967)) (lf 3424565)) (node (node (lf 1286173) (lf 1080949679992864796) (lf 1286173) (lf 1286173)) (node (lf 15637979273) (lf 1044957719029415956) (lf 15637979273) (lf 15637979273)) (node (lf 62129722499121) (lf 8707745999584586399782) (lf 62129722499121) (lf 62129722499121)) (lf 3228003))) (node (node (node (lf 1613957) (lf 864770297587499024) (lf 1613957) (lf 1613957)) (node (lf 1515657) (lf 113261375242286) (lf 1515657) (lf 1515657)) (node (lf 47834326425623) (lf 1099000916973879352) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227553884) (lf 8707746009480191049784) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85771370446980) (lf 864770301345923088) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852204083) (lf 13825130574) (lf 7852204083) (lf 7852204083)) (node (lf 1925349) (lf 8560054936911655288840) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 1946329107) (lf 983064) (lf 1946329107) (lf 1946329107)) (node (lf 1581247) (lf 1004413776705437704) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 9002893890470824935436) (lf 15906726059) (lf 15906726059)) (lf 3440961)) (node (node (lf 88521223348365) (lf 12214255660) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 1004423674323501094) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 8560118005998136262698) (lf 1990771) (lf 1990771)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 8043483056850111528976) (lf 11208417415) (lf 11208417415)) (node (lf 128655344099466) (lf 95665565466670) (lf 128655344099466) (lf 128655344099466)) (node (lf 138003542139083) (lf 990900782491205702) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 8707854102468317904964) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 9298140877041540218896) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 983136) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443580645) (lf 8707691939896383438856) (lf 16443580645) (lf 16443580645)) (lf 3522841)) (node (node (lf 12282159251) (lf 927827290380140572) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 122604942131212) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 936830091722620948) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195211)) (node (node (lf 1319063) (lf 927847081589604396) (lf 1319063) (lf 1319063)) (node (lf 114912858300559) (lf 1004423674591936554) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 891813885987192880) (lf 2007157) (lf 2007157)) (lf 3391869)))) (node (node (node (node (lf 548869) (lf 13086588952) (lf 548869) (lf 548869)) (node (lf 6509830169) (lf 138546787303468) (lf 6509830169) (lf 6509830169)) (node (lf 16174948559) (lf 129749620351024) (lf 16174948559) (lf 16174948559)) (node (lf 66528306077753) (lf 1062958370958917680) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2885804043) (lf 95667175669776) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 9298239977124063477814) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553297944732) (lf 1004423677276291154) (lf 138553297944732) (lf 138553297944732)) (lf 2105473)) (node (node (lf 114909770817677) (lf 113254932512792) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953526455) (lf 122604942254092) (lf 12953526455) (lf 12953526455)) (node (lf 16577781927) (lf 747674507178983436) (lf 16577781927) (lf 16577781927)) (lf 3326251)) (node (node (lf 6107389979) (lf 8855301932278463594524) (lf 6107389979) (lf 6107389979)) (node (lf 1035941177349128326) (lf 122605479002132) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 765703199339659302) (lf 16040911023) (lf 16040911023)) (lf 3244381))) (node (node (node (lf 872488965) (lf 14630469667) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 819750797746552878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2007251) (lf 1004410481391730744) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 8707691962986127622194) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944059559941) (lf 102264245534736) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 12885688384) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 8559919828922833928200) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 10134659219) (lf 1080963973643681816) (lf 10134659219) (lf 10134659219)) (node (lf 16980074653) (lf 860280996443275272) (lf 16980074653) (lf 16980074653)) (node (lf 1974505) (lf 7231925394598193938444) (lf 1974505) (lf 1974505)) (lf 3473719)) (node (node (lf 18143888187405) (lf 819750793317302316) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044949476048404616) (lf 91263693357094) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 111225898279995991999184944) (lf 9003074048749571244070) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 981863889643962384) (lf 2617319431) (lf 2617319431)) (node (lf 127555698213000) (lf 131953073193006) (lf 127555698213000) (lf 127555698213000)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 8560226100085774745656) (lf 16980599021) (lf 16980599021))) (node (node (lf 3154255887) (lf 9664462864) (lf 3154255887) (lf 3154255887)) (node (lf 169332575764530) (lf 13825409102) (lf 169332575764530) (lf 169332575764530)) (node (lf 1990887) (lf 936823494652854280) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 10182728842672787832836) (lf 119853210615832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 1004423672310235144) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155)) (lf 3178821)) (node (node (lf 14832345237) (lf 100062001020972) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478159274122) (lf 1062972118746890278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 8707746001783609655338) (lf 8255332435) (lf 8255332435)) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 9297861653864642740240) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964941) (lf 1135002771931463726) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675162) (lf 1099000917913403462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 9003074068540780544074) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9346855575561) (lf 1080943083460100112) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 16912449656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1941733) (lf 9002893888271801679880) (lf 1941733) (lf 1941733)) (lf 3440925)) (node (node (lf 18143619751945) (lf 85769960390684) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 1098959680723877908) (lf 138554371817700) (lf 138554371817700)) (lf 3359055)) (node (node (lf 1269911) (lf 105561169854508) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 1099000916034355242) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 990893079265738800) (lf 8121131109) (lf 8121131109)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 10469531676) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 131948912312364) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 134155384815664) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417144) (lf 945870276460675120) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5033517067) (lf 783705508053106704) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622097) (lf 12482953274) (lf 35737416622097) (lf 35737416622097)) (node (lf 778327) (lf 1044957723861254236) (lf 778327) (lf 778327)) (lf 8658067521)) (node (node (lf 936836693155233932) (lf 131948911886360) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11584834533905444192282) (lf 122608834625599) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66528037642343) (lf 6789167508031340363788) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)) (node (node (lf 12550643867) (lf 10469769244) (lf 12550643867) (lf 12550643867)) (node (lf 1712327) (lf 1004403881905946644) (lf 1712327) (lf 1712327)) (node (lf 62129856946281) (lf 891803990382477350) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 16912449571) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 837765194645454894) (lf 12282290311) (lf 12282290311)) (node (lf 2007261) (lf 936853738202202168) (lf 2007261) (lf 2007261)) (node (lf 9298289549712696230074) (lf 9002893911361545863218) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887652990688889487364) (lf 8855274904083629555728) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619585683) (lf 8043708263219759530048) (lf 102816619585683) (lf 102816619585683)) (node (lf 942183) (lf 7231790284410349322248) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 12013723795) (lf 105559559241752) (lf 12013723795) (lf 12013723795)) (node (lf 138551351525532) (lf 1004400582565707784) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315742763) (lf 7231952416195958210572) (lf 7315742763) (lf 7315742763)) (lf 3359035)) (node (node (lf 10478164982626875818004) (lf 927837185984806956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 58829174300683) (lf 1004400584578973734) (lf 58829174300683) (lf 58829174300683)) (node (lf 132507057856721) (lf 936842186350526506) (lf 132507057856721) (lf 132507057856721)) (lf 3391851))) (node (node (node (lf 4764917767) (lf 1134986279256260624) (lf 4764917767) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 927837187193028654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 67626206978123) (lf 1044957722250641476) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050861) (lf 9003056044246666379320) (lf 17249050861) (lf 17249050861))) (node (node (lf 5301985295) (lf 927820693847523344) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 16107044950) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 1098953083654111240) (lf 1876069) (lf 1876069)) (lf 3490065)) (node (node (lf 1237015) (lf 138546787385368) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705503264) (lf 1098983321566609416) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 62129722712109) (lf 765693303735009300) (lf 62129722712109) (lf 62129722712109)) (lf 3293509)) (node (node (lf 270359) (lf 864793387331960876) (lf 270359) (lf 270359)) (node (lf 61028331806791) (lf 860285396771553322) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 828760191729549360) (lf 16443662547) (lf 16443662547)) (lf 3424633))) (node (node (node (lf 1188959098322862084) (lf 864770297587662864) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941189349415) (lf 864791192066850870) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057755) (lf 1004423676739420234) (lf 68725987057755) (lf 68725987057755)) (lf 2105567)) (node (node (lf 18143082815497) (lf 864776894657298456) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 981897976518230094) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 95667980976156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1459221259480481796) (lf 1004418175020449804) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211047) (lf 8707691946493453205524) (lf 7584211047) (lf 7584211047)) (lf 3539279)) (node (node (lf 1237135) (lf 14630469676) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 122607894986800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554908754148) (lf 891820483057057840) (lf 138554908754148) (lf 138554908754148)) (lf 878287698908119056)))) (node (node (node (node (lf 1138821) (lf 13087211564) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 1135039055815114796) (lf 319523) (lf 319523)) (node (lf 12470404365078690807826) (lf 1004411580500721714) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615707) (lf 1098992666072973360) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 12483231802) (lf 62126769446957) (lf 62126769446957)) (node (lf 70925010313297) (lf 1062977070374420584) (lf 70925010313297) (lf 70925010313297)) (lf 8657969249)) (node (node (lf 1543675923) (lf 837765192095219736) (lf 1543675923) (lf 1543675923)) (node (lf 12550824107) (lf 127558314950719) (lf 12550824107) (lf 12550824107)) (node (lf 1621361843598311524) (lf 882782497342357516) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309873)) (node (node (lf 12550627467) (lf 927827290917290012) (lf 12550627467) (lf 12550627467)) (node (lf 1712325) (lf 1004413777510744084) (lf 1712325) (lf 1712325)) (node (lf 62129722695761) (lf 1062940778772693030) (lf 62129722695761) (lf 62129722695761)) (lf 3490145))) (node (node (node (lf 1122437) (lf 79167790186512) (lf 1122437) (lf 1122437)) (node (lf 1368201) (lf 864786791738638382) (lf 1368201) (lf 1368201)) (node (lf 2007189) (lf 1044957721445335096) (lf 2007189) (lf 2007189)) (node (lf 70926889492573) (lf 9003056040948131495986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 702640716170477700) (lf 7600923328666862616592) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053122240658) (lf 1080969471202164800) (lf 133053122240658) (lf 133053122240658)) (node (lf 876579) (lf 747672308155727880) (lf 876579) (lf 876579)) (lf 3350935)) (node (node (lf 14161436819) (lf 704536) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 1004410478170505224) (lf 532543) (lf 532543)) (node (lf 109412288176133265261412394) (lf 8707691942095406694412) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3522875)) (node (node (lf 86322065875085) (lf 95665565057068) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 1004411579695415334) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1085498367919587536) (lf 1098971775351783466) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 6862891436130552741904) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 95665565384750) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033349713947) (lf 1099000917779185732) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549853) (lf 9002902928456405270596) (lf 16980549853) (lf 16980549853))) (node (node (lf 13892722831) (lf 927820696129224720) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 131956025983066) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 9002812823478508863496) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 5838675991) (lf 819740897712635932) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231119008) (lf 860278797688422412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429734148749317144620) (lf 801722100888240148) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260743)) (node (node (lf 221199) (lf 1080966172666970156) (lf 221199) (lf 221199)) (node (lf 100949364644900102929432590) (lf 1004410480452206634) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 1044932977064558640) (lf 16846315731) (lf 16846315731)) (lf 3539321))) (node (node (node (lf 9731907719) (lf 981863889644126224) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122137102) (lf 12214599734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1567320846489067610) (lf 1099000918181838922) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2056415)) (node (node (lf 44533509398541) (lf 1080949679992307736) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558553) (lf 131949449314390) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 9003056017858387312648) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 1269787) (lf 783712105122873372) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 1062954524816015372) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 9002902902068126203924) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 8191210140627507527822) (lf 16912449580) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 111063492804656) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 990899676335603760) (lf 8121147447) (lf 8121147447)) (lf 878297594512916496))))) (node (node (node (node (node (lf 90117) (lf 1080943082922598416) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 6443155500) (lf 6509830173) (lf 6509830173)) (node (lf 1513262256791076880) (lf 127550328660016) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 135805928259766) (lf 945864778902454320) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1812045835) (lf 6715398548333900709904) (lf 1812045835) (lf 1812045835)) (node (lf 855780147877691534) (lf 1080963973643943990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 1044957723055947856) (lf 14832853149) (lf 14832853149)) (lf 1958111)) (node (node (lf 79724190736521) (lf 102258474057752) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 131949449314400) (lf 8120639513) (lf 8120639513)) (node (lf 16040911047) (lf 7674512144379207122956) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 6107127827) (lf 105563585773596) (lf 6107127827) (lf 6107127827)) (node (lf 12027736550504384708614) (lf 1004393986301149204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 8707908119275567382548) (lf 16040943823) (lf 16040943823)) (lf 3539287))) (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8043600166933097791534) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 1062972119552196658) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 1062977062656868400) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 8855256889685120040976) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795126800) (lf 113262583201856) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12987084341976450695200) (lf 1099008066416705644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17248952513)) (node (node (lf 3422773267) (lf 1135002771930857496) (lf 3422773267) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 1004384089891045384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145189) (lf 1062926485121531916) (lf 16175145189) (lf 16175145189)) (lf 3359031)) (node (node (lf 15944730714125) (lf 85769960816668) (lf 15944730714125) (lf 15944730714125)) (node (lf 1908945) (lf 1062972117538930708) (lf 1908945) (lf 1908945)) (node (lf 70926084153393) (lf 8117459196424061763622) (lf 70926084153393) (lf 70926084153393)) (lf 3309923))) (node (node (node (lf 1105927) (lf 9663873040) (lf 1105927) (lf 1105927)) (node (lf 1908921) (lf 11677646894) (lf 1908921) (lf 1908921)) (node (lf 12618104422856248672326) (lf 891820491177246788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020102025498824900700) (lf 8707755016679445807160) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 85771571798148) (lf 113259361976336) (lf 85771571798148) (lf 85771571798148)) (node (lf 7852154901) (lf 119860592590926) (lf 7852154901) (lf 7852154901)) (node (lf 1990885) (lf 801715503818473480) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 15944596496389) (lf 16912449560) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564859) (lf 945860934235734024) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819)) (lf 3506497)) (node (node (lf 10805813397) (lf 927841584031383596) (lf 10805813397) (lf 10805813397)) (node (lf 981897982089117834) (lf 1044940128051331110) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 8707691958588081111082) (lf 7852679251) (lf 7852679251)) (lf 3506545))) (node (node (node (lf 13355901063) (lf 702640713149677584) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 1135002771931267118) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003407855819) (lf 1004423676470984774) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 8707908145663846449220) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 1080943082923098128) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 16912449632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1908965) (lf 8117450172732132589576) (lf 1908965) (lf 1908965)) (lf 3244315)) (node (node (lf 12282159239) (lf 981870486713892892) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1004400582834143244) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 990873288056373268) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244363)) (node (node (lf 1319055) (lf 105558888153132) (lf 1319055) (lf 1319055)) (node (lf 131405666967751) (lf 1044940128319766570) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867123) (lf 909828284765110320) (lf 68727597867123) (lf 68727597867123)) (lf 3416479)))) (node (node (node (node (lf 90119) (lf 286744) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 119853210615852) (lf 4362346513) (lf 4362346513)) (node (lf 14027448465) (lf 129757338239024) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259515496) (lf 1098987168514752560) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033287691) (lf 8043564121643404345360) (lf 5033287691) (lf 5033287691)) (node (lf 35737416622125) (lf 105565599039546) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 1044957723190165586) (lf 1826911) (lf 1826911)) (lf 8658067577)) (node (node (lf 720655664502898824) (lf 5771722776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12886417590) (lf 122605479125012) (lf 12886417590) (lf 12886417590)) (node (lf 15503777959) (lf 6789149493632830849036) (lf 15503777959) (lf 15503777959)) (lf 3440941)) (node (node (lf 85232590957988797898440714) (lf 113260167282716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14027382981) (lf 860285395295158292) (lf 14027382981) (lf 14027382981)) (node (lf 16040714415) (lf 801731996492890150) (lf 16040714415) (lf 16040714415)) (lf 3277149))) (node (node (node (lf 1409359877) (lf 786467) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 9297978763947629002798) (lf 12282355879) (lf 12282355879)) (node (lf 1728661) (lf 891817741928415288) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 9002839868166017318962) (lf 16846315707) (lf 16846315707))) (node (node (lf 24740957921293) (lf 7600896307069098344464) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873587) (lf 131954281152576) (lf 3959873587) (lf 3959873587)) (node (lf 876645) (lf 8707493781512778776584) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 10403094675) (lf 100063611633688) (lf 10403094675) (lf 10403094675)) (node (lf 16980123805) (lf 1004396184519131144) (lf 16980123805) (lf 16980123805)) (node (lf 1925227) (lf 8560090967907697573900) (lf 1925227) (lf 1925227)) (lf 3506487)) (node (node (lf 51129505521677) (lf 837765192095219756) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663051) (lf 105014500917286) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 828755793683021866) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3228009))) (node (node (node (lf 4764803079) (lf 79171279847440) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 11677925422) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 1004418178778546244) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 8707800052675719594040) (lf 16980599005) (lf 16980599005))) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 1387172460663029780) (lf 138552290541646) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1990891) (lf 990866690986606600) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 10537312403) (lf 1080983764853276696) (lf 10537312403) (lf 10537312403)) (node (lf 11806208975238511067168) (lf 1044957718224109576) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187)) (lf 3195205)) (node (node (lf 14832345229) (lf 1080963973643681836) (lf 14832345229) (lf 14832345229)) (node (lf 1695823) (lf 1098983323579875366) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 8707908131370195288106) (lf 7718199347) (lf 7718199347)) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 783705503087034384) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 9224371956933029609626) (lf 936859785985917002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 9003074071839315427408) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854093) (lf 9298239956233342550032) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 113256140816462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547845) (lf 8560199052099731406856) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 31337759285257) (lf 1134992876326191132) (lf 31337759285257) (lf 31337759285257)) (node (lf 178127595151426) (lf 1004410478438940684) (lf 178127595151426) (lf 178127595151426)) (node (lf 138554573168868) (lf 8560090972305744085012) (lf 138554573168868) (lf 138554573168868)) (lf 3440975)) (node (node (lf 1269903) (lf 1135012667535654956) (lf 1269903) (lf 1269903)) (node (lf 131405532684431) (lf 105015306240048) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681444) (lf 1044936275599491120) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 360483) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 8053850156) (lf 12953329821) (lf 12953329821)) (node (lf 63228026216531) (lf 1004403883919212594) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710125199416) (lf 990906273405468720) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9597722763) (lf 9297942718657935556624) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 119859250413626) (lf 62126769446959) (lf 62126769446959)) (node (lf 778319) (lf 1062972122370768988) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 936836693155233928) (lf 8053424152) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11585104751532957909034) (lf 122609103093823) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66528037642341) (lf 8560054939110678544396) (lf 66528037642341) (lf 66528037642341)) (lf 3506479)) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 14027382921) (lf 882810540257738772) (lf 14027382921) (lf 14027382921)) (node (lf 62129856946257) (lf 936839987327270950) (lf 62129856946257) (lf 62129856946257)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 8855274920576303972398) (lf 15503646887) (lf 15503646887)) (node (lf 1810581) (lf 1004418177973239864) (lf 1810581) (lf 1810581)) (node (lf 2072701) (lf 9002920932959310135346) (lf 2072701) (lf 2072701))) (node (node (lf 9887652997285959254020) (lf 837748703581650960) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 8855365002464456196160) (lf 133603213631667) (lf 133603213631667)) (node (lf 843843) (lf 8117233999950018412552) (lf 843843) (lf 843843)) (lf 3293443)) (node (node (lf 14161207443) (lf 1080969471201902616) (lf 14161207443) (lf 14161207443)) (node (lf 16912957596) (lf 860288693024784392) (lf 16912957596) (lf 16912957596)) (node (lf 7449960523) (lf 7305739392490930634764) (lf 7449960523) (lf 7449960523)) (lf 3391803)) (node (node (lf 10478164982626875817996) (lf 95663283355692) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979607051) (lf 860288695038050342) (lf 58829979607051) (lf 58829979607051)) (node (lf 141303419347153) (lf 990885382684278826) (lf 141303419347153) (lf 141303419347153)) (lf 3178861))) (node (node (node (lf 4765048839) (lf 702640709660016656) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 927837188803641390) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398212635) (lf 1062957277017636932) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050845) (lf 9003074058645175894072) (lf 17249050845) (lf 17249050845))) (node (node (lf 9731956875) (lf 8043708236831480463376) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 983126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315726437) (lf 8117369107938839773192) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 1677910035) (lf 131949449314328) (lf 1677910035) (lf 1677910035)) (node (lf 96718788228421268019740704) (lf 1099000913752653832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68727060930661) (lf 6789167512429386874900) (lf 68727060930661) (lf 68727060930661)) (lf 3342661)) (node (node (lf 270351) (lf 12482723884) (lf 270351) (lf 270351)) (node (lf 61028197556295) (lf 860288695306485802) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 882803388063301680) (lf 16443662515) (lf 16443662515)) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 9664036880) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 113261912113206) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332555816989) (lf 1044946177043005514) (lf 53332555816989) (lf 53332555816989)) (lf 2105535)) (node (node (lf 26939175837705) (lf 10469212184) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 113257751511118) (lf 4362543159) (lf 4362543159)) (node (lf 7449944167) (lf 8707854069482969071624) (lf 7449944167) (lf 7449944167)) (lf 3473695)) (node (node (lf 10330428896601853558792) (lf 7600842270470639566876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1459221259480481796) (lf 1004423672578670604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 9002839851673342902292) (lf 7584211023) (lf 7584211023)) (lf 3211601)) (node (node (lf 1826967) (lf 786476) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125265038) (lf 107764957872176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 909834881834975280) (lf 2023543) (lf 2023543)) (lf 79167790276624)))) (node (node (node (node (lf 1204357) (lf 878301994572759086) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 138546787581996) (lf 352291) (lf 352291)) (node (lf 12470512451469747699730) (lf 1004423675128807474) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615675) (lf 1062964968028782640) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476787339) (lf 7600878292670588829712) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 138550948364346) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332555735073) (lf 1099005865245966440) (lf 53332555735073) (lf 53332555735073)) (lf 8657969217)) (node (node (lf 1812111379) (lf 864786790262095896) (lf 1812111379) (lf 1812111379)) (node (lf 12550824091) (lf 129757338239039) (lf 12550824091) (lf 12550824091)) (node (lf 1621361844068098150) (lf 891789696731316236) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3326257)) (node (node (lf 14698111115) (lf 8855364982673246896156) (lf 14698111115) (lf 14698111115)) (node (lf 15638077637) (lf 1004417076045676564) (lf 15638077637) (lf 15638077637)) (node (lf 62129722695729) (lf 1098969576328527910) (lf 62129722695729) (lf 62129722695729)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 783705503086870544) (lf 10000375941) (lf 10000375941)) (node (lf 1908903) (lf 864786792409727022) (lf 1908903) (lf 1908903)) (node (lf 16443285653) (lf 1062950674377465912) (lf 16443285653) (lf 16443285653)) (node (lf 68727329366109) (lf 9003074055346641010738) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 702640716170477700) (lf 864770299064221712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390676114) (lf 1080969471739166784) (lf 133053390676114) (lf 133053390676114)) (node (lf 942115) (lf 8707610875103090622472) (lf 942115) (lf 942115)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 14630469656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 891817738707189768) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 9002839847275296391180) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 10537361557) (lf 1135002771930857516) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519691862294538) (lf 1004413778718703654) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1153054011731837136) (lf 9002812842170206535722) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 7084252365015470014480) (lf 13355786375) (lf 13355786375)) (node (lf 102266259726474) (lf 981880382721572910) (lf 102266259726474) (lf 102266259726474)) (node (lf 67626072694811) (lf 1004413780866187334) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980484317) (lf 8707773037675025088580) (lf 16980484317) (lf 16980484317))) (node (node (lf 11745222795) (lf 1080943082923016208) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 14630715482) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693637) (lf 7231952413996934955016) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 3691175955) (lf 837755296490553372) (lf 3691175955) (lf 3691175955)) (node (lf 565315) (lf 1004393985764278284) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 828743699055116308) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293511)) (node (node (lf 188431) (lf 102262634922028) (lf 188431) (lf 188431)) (node (lf 100949364644899552838074382) (lf 1004411579963850794) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 1062947375842476080) (lf 16846315699) (lf 16846315699)) (lf 3187075))) (node (node (node (lf 9731907717) (lf 79171280011280) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 131953610063926) (lf 96218744414351) (lf 96218744414351)) (node (lf 1567305453124927516) (lf 945870283775557712) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2056383)) (node (node (lf 26940249612297) (lf 85769960259608) (lf 26940249612297) (lf 26940249612297)) (node (lf 66524816023607) (lf 1080983764853325914) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449927751) (lf 9003074032256896827400) (lf 7449927751) (lf 7449927751)) (lf 3211559)) (node (node (lf 1946378259) (lf 100066027552796) (lf 1946378259) (lf 1946378259)) (node (lf 47834057990151) (lf 1062972117002059788) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 9002920916466635718676) (lf 16175194347) (lf 16175194347)) (lf 3277139)) (node (node (lf 1318945) (lf 113256140750892) (lf 1318945) (lf 1318945)) (node (lf 53331750412305) (lf 122609103093808) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798679) (lf 1044942872669356080) (lf 7986798679) (lf 7986798679)) (lf 878301992559493136))))) (node (node (node (node (node (lf 155653) (lf 1080943082922860560) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 131948912230444) (lf 2214797329) (lf 2214797329)) (node (lf 1513271052884099088) (lf 127556167467056) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528440393833) (lf 990900775847247920) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2885787659) (lf 6862972500923845558288) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 1080963973644025910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053766813) (lf 1062972121565462608) (lf 139103053766813) (lf 139103053766813)) (lf 1958079)) (node (node (lf 114908697059469) (lf 105557411594264) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023577) (lf 1135039055815114848) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 8559955859918876213260) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 3959644171) (lf 7600923335263932383260) (lf 3959644171) (lf 3959644171)) (node (lf 15503843527) (lf 1004396185324437524) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 9003056024455457079316) (lf 16040943791) (lf 16040943791)) (lf 3359067))) (node (node (node (lf 873778601320824964) (lf 12885450816) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10847144912193109418018) (lf 819750796135940142) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1810643) (lf 1099000916571226162) (lf 1810643) (lf 1810643)) (node (lf 16980599003) (lf 1099005860212703280) (lf 16980599003) (lf 16980599003))) (node (node (lf 7453250302387237781643) (lf 819734305072136208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333678096) (lf 12885606464) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 106390194929471084095471648) (lf 630578717843881992) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304157569216)) (node (node (lf 5570256915) (lf 864791188308672536) (lf 5570256915) (lf 5570256915)) (node (lf 12953542813) (lf 860278797419986952) (lf 12953542813) (lf 12953542813)) (node (lf 16175145189) (lf 1098955282677366796) (lf 16175145189) (lf 16175145189)) (lf 3408183)) (node (node (lf 51129237069845) (lf 1080949680529866780) (lf 51129237069845) (lf 51129237069845)) (node (lf 1712265) (lf 1099000914557960212) (lf 1712265) (lf 1712265)) (node (lf 62129454063665) (lf 8707800042780114944038) (lf 62129454063665) (lf 62129454063665)) (lf 3342691))) (node (node (node (lf 1006706695) (lf 927820693310210064) (lf 1006706695) (lf 1006706695)) (node (lf 1908873) (lf 119858445107246) (lf 1908873) (lf 1908873)) (node (lf 12618104422856248672278) (lf 1004411581708681284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599029) (lf 8560199078488010473528) (lf 16980599029) (lf 16980599029))) (node (node (lf 1171471) (lf 9664380944) (lf 1171471) (lf 1171471)) (node (lf 7852204053) (lf 13825212494) (lf 7852204053) (lf 7852204053)) (node (lf 1876163) (lf 828737101985349640) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 1946361877) (lf 1080977167783411736) (lf 1946361877) (lf 1946361877)) (node (lf 1564855) (lf 1004418174752014344) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 8707800028486463782924) (lf 16040943787) (lf 16040943787)) (lf 3522881)) (node (node (lf 10805813389) (lf 100061329932332) (lf 10805813389) (lf 10805813389)) (node (lf 1053955576127045770) (lf 1044957720237375526) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 9002839863767970807850) (lf 7852679219) (lf 7852679219)) (lf 3539313))) (node (node (node (lf 13356032135) (lf 8855139796094808195088) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 1080959576134516782) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029675210) (lf 1044957722384859206) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 9003056050843736145988) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 79172891050000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 16107110512) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 100065692762246) (lf 85768349777948) (lf 100065692762246) (lf 100065692762246)) (node (lf 1663171) (lf 860288693293219852) (lf 1663171) (lf 1663171)) (node (lf 131957302051044) (lf 1044916484390125588) (lf 131957302051044) (lf 131957302051044)) (lf 3260747)) (node (node (lf 1564833) (lf 105559559241772) (lf 1564833) (lf 1564833)) (node (lf 114912858267791) (lf 1044957720505810986) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131123) (lf 936849882931986480) (lf 8121131123) (lf 8121131123)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 878297595318222876) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 119854821228588) (lf 6509830161) (lf 6509830161)) (node (lf 16174948497) (lf 134148203733040) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515448) (lf 936859778536783920) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2885902347) (lf 783705506442493968) (lf 2885902347) (lf 2885902347)) (node (lf 26941189365777) (lf 8855301948771138011194) (lf 26941189365777) (lf 26941189365777)) (node (lf 794719) (lf 1062972121699680338) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 7674566190327676371080) (lf 119852807585816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 122606687084582) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 9002758782482003574796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359023)) (node (node (lf 10537361555) (lf 10469687324) (lf 10537361555) (lf 10537361555)) (node (lf 1630405) (lf 1004400583371014164) (lf 1630405) (lf 1630405)) (node (lf 8855513644349823500462) (lf 828753594659766310) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342685))) (node (node (node (lf 4630585349) (lf 16107044899) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 7084387489496965791790) (lf 11745419399) (lf 11745419399)) (node (lf 16443400389) (lf 1004411580903374904) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 7748515314347014651954) (lf 16846250203) (lf 16846250203))) (node (node (lf 80999653353768227677749252) (lf 8043618164838932889616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405331) (lf 12885884992) (lf 3691405331) (lf 3691405331)) (node (lf 942181) (lf 9002641686692668473352) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 12013707411) (lf 12482723864) (lf 12013707411) (lf 12013707411)) (node (lf 12886425756) (lf 122604673695752) (lf 12886425756) (lf 12886425756)) (node (lf 8255283307) (lf 8707664920497642422284) (lf 8255283307) (lf 8255283307)) (lf 3522871)) (node (node (lf 51129237020685) (lf 864786790262095916) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 122606686961702) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991730552880) (lf 882798990016774186) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 1080943082922508304) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 138550143057966) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626206978131) (lf 1004423676336767044) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050869) (lf 8707854095871248138296) (lf 17249050869) (lf 17249050869))) (node (node (lf 5301723147) (lf 9664659472) (lf 5301723147) (lf 5301723147)) (node (lf 169332575764500) (lf 14630469718) (lf 169332575764500) (lf 169332575764500)) (node (lf 1990851) (lf 1044909887320358920) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 10537312389) (lf 1135026961187029016) (lf 10537312389) (lf 10537312389)) (node (lf 11806492703664705568816) (lf 1062954524547579912) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1941613) (lf 747678905225494548) (lf 1941613) (lf 1941613)) (lf 3227973)) (node (node (lf 8117288054694580748428) (lf 100063611633708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535523139655) (lf 1099000915765919782) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 9003056036550084984874) (lf 16577896691) (lf 16577896691)) (lf 3375481))) (node (node (node (lf 9739988966106397196292) (lf 819734300642869264) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351139264859291660) (lf 7600923349557583544374) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9224371956382669815962) (lf 1004417079669555274) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8707908158857985982556) (lf 2105591) (lf 2105591))) (node (node (lf 26939175854089) (lf 1134986279257047056) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 981897974907617358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2007269) (lf 8560226073697495678984) (lf 2007269) (lf 2007269)) (lf 3359007)) (node (node (lf 84626873552489231146975240) (lf 6715398554930970476572) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 178125514752004) (lf 1004411577950584844) (lf 178125514752004) (lf 178125514752004)) (node (lf 1957999) (lf 9002812830075578630164) (lf 1957999) (lf 1957999)) (lf 3457359)) (node (node (lf 1564827) (lf 13825065004) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125297862) (lf 122607492284464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980549875) (lf 1062950674377408560) (lf 16980549875) (lf 16980549875)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 548908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 138546787385388) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 882810542271004722) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 1044949469739221040) (lf 2056315) (lf 2056315))) (node (node (lf 10403029131) (lf 6863008529720864587792) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 12483035194) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (lf 8658034785)) (node (node (lf 936836693155217544) (lf 138546786959384) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11585104751532957909018) (lf 122609640030271) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282196226605860044900) (lf 801717702841729036) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178801)) (node (node (lf 12550627475) (lf 10469965852) (lf 12550627475) (lf 12550627475)) (node (lf 1908935) (lf 1004410478975811604) (lf 1908935) (lf 1908935)) (node (lf 62129856913489) (lf 990883183661023270) (lf 62129856913489) (lf 62129856913489)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 1135026965952036954) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 837765196256067630) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 2007237) (lf 1004423675531460664) (lf 2007237) (lf 2007237)) (node (lf 68727732019293) (lf 8707800049377184710706) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86321394720907) (lf 9297996761853464100880) (lf 86321394720907) (lf 86321394720907)) (node (lf 102266796662930) (lf 1080969471202082880) (lf 102266796662930) (lf 102266796662930)) (node (lf 843811) (lf 8559955857719852957704) (lf 843811) (lf 843811)) (lf 3318163)) (node (node (lf 12013756563) (lf 105561169854488) (lf 12013756563) (lf 12013756563)) (node (lf 16913006748) (lf 1004403881100640264) (lf 16913006748) (lf 16913006748)) (node (lf 8255266891) (lf 7674674273965792755724) (lf 8255266891) (lf 8255266891)) (lf 3440955)) (node (node (lf 10478164980977407000588) (lf 95663954444332) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12175328519692063694914) (lf 1004403883113906214) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9445818464107210014928) (lf 1044928579018031146) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 6420169578360718196752) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 9298086850338686091310) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 67626206978075) (lf 1062972120760156228) (lf 67626206978075) (lf 67626206978075)) (node (lf 139104664527069) (lf 8117459212916736180292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731956871) (lf 927820694518611984) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 16912449622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 8560090965708674318344) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 1677910023) (lf 1135039055815114776) (lf 1677910023) (lf 1677910023)) (node (lf 12953526433) (lf 860268902083624972) (lf 12953526433) (lf 12953526433)) (node (lf 68727060930605) (lf 7231889370199221420052) (lf 68727060930605) (lf 68727060930605)) (lf 3162439)) (node (node (lf 516129) (lf 102260353220652) (lf 516129) (lf 516129)) (node (lf 43435743043599) (lf 1004403883382341674) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 936846584397054000) (lf 16577880275) (lf 16577880275)) (lf 3473785))) (node (node (node (lf 1188963496839159814) (lf 927820693310373904) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 61026184060943) (lf 12214517814) (lf 61026184060943) (lf 61026184060943)) (node (lf 68725718605853) (lf 1044957722653294666) (lf 68725718605853) (lf 68725718605853)) (lf 2056439)) (node (node (lf 44531361882121) (lf 981870486713761816) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 1080977168320561230) (lf 3825655833) (lf 3825655833)) (node (lf 7986815079) (lf 9003001974662858768392) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 10330428900450345598984) (lf 783712103512260636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1613957) (lf 1044940126306500620) (lf 1613957) (lf 1613957)) (node (lf 7584210991) (lf 8707745989688981749780) (lf 7584210991) (lf 7584210991)) (lf 3244369)) (node (node (lf 1564815) (lf 16107044908) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 122608700391472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147507) (lf 936856480001851440) (lf 8121147507) (lf 8121147507)) (lf 79169333854224)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 7084369475098456277038) (lf 417827) (lf 417827)) (node (lf 12470512453668770955282) (lf 1044940128856637490) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255266907) (lf 1044956066809086000) (lf 8255266907) (lf 8255266907))) (node (node (lf 13624270987) (lf 819734302790434832) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 8855364999165921312826) (lf 62126769446929) (lf 62126769446929)) (node (lf 70925010313249) (lf 1099005860212703327) (lf 70925010313249) (lf 70925010313249)) (lf 8657838145)) (node (node (lf 3422724115) (lf 11677319192) (lf 3422724115) (lf 3422724115)) (node (lf 16845856947) (lf 860264503768612872) (lf 16845856947) (lf 16845856947)) (node (lf 1621361844068098148) (lf 936825693676109836) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3375413)) (node (node (lf 14698373275) (lf 1080949679992782876) (lf 14698373275) (lf 14698373275)) (node (lf 1908933) (lf 1004418175557320724) (lf 1908933) (lf 1908933)) (node (lf 70926084186193) (lf 9002812839971183280166) (lf 70926084186193) (lf 70926084186193)) (lf 3539297))) (node (node (node (lf 1155205) (lf 819734300642705424) (lf 1155205) (lf 1155205)) (node (lf 12416508041) (lf 8855301942174068244526) (lf 12416508041) (lf 12416508041)) (node (lf 1098999269451923604) (lf 1062950674377728056) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14020102025499227619436) (lf 7305793459875714990136) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 79174300680324) (lf 864770299735310352) (lf 79174300680324) (lf 79174300680324)) (node (lf 1089973376620322962) (lf 9298239982621621616704) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 106994141370981130044981282) (lf 765686706665242632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 1220629) (lf 786456) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 1004411577682149384) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 8117450174931155845132) (lf 16846266603) (lf 16846266603)) (lf 3375425)) (node (node (lf 10537361549) (lf 837769590141796396) (lf 10537361549) (lf 10537361549)) (node (lf 129207314800843) (lf 1004417077253636134) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731804368) (lf 7231952432688632627242) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3441009))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124075) (lf 9298140893534214635566) (lf 128655344124075) (lf 128655344124075)) (node (lf 67626072629275) (lf 945864786217418822) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131228) (lf 8707800059272789360708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13892706443) (lf 8855419019271705673744) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 138553095848026) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549)) (lf 3473689)) (node (node (lf 5838659603) (lf 864776894657429532) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 860280996711710732) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 882786895388868628) (lf 139104396091627) (lf 139104396091627)) (lf 3342663)) (node (node (lf 86441664369572614215221262) (lf 1135009369000722476) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858300615) (lf 1004413778987139114) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 1098976173398310960) (lf 16309182643) (lf 16309182643)) (lf 3219847))) (node (node (node (lf 1122437) (lf 1080943082922672144) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 12214796342) (lf 131403384971431) (lf 131403384971431)) (node (lf 1567320846287716380) (lf 1004418179583852624) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2023663)) (node (node (lf 44533509398537) (lf 1134992876326060056) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136281) (lf 1135026961187078234) (lf 66524279136281) (lf 66524279136281)) (node (lf 6912794663) (lf 666609713886167052) (lf 6912794663) (lf 6912794663)) (lf 3227943)) (node (node (lf 3959660571) (lf 8855256896282189807644) (lf 3959660571) (lf 3959660571)) (node (lf 56630687883271) (lf 1098983321835044876) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194343) (lf 8560226080294565445652) (lf 16175194343) (lf 16175194343)) (lf 3359063)) (node (node (lf 2214830105) (lf 1080977167783411756) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 122609505796144) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1062957271447273520) (lf 7986667575) (lf 7986667575)) (lf 878304191582781456))))) (node (node (node (node (node (lf 286725) (lf 1135014318145765392) (lf 286725) (lf 286725)) (node (lf 4362346521) (lf 8053768236) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756624) (lf 127558314950704) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 70926621122665) (lf 1044943972181000240) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033271307) (lf 7084333429808762830864) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1080963974181027894) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353181) (lf 1099000918584492112) (lf 16980353181) (lf 16980353181)) (lf 9445859000902036996286)) (node (node (lf 114908697043081) (lf 360472) (lf 114908697043081) (lf 114908697043081)) (node (lf 11511308769138242404376) (lf 1135039055815180400) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16577781959) (lf 9002677717688710758412) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 6107127819) (lf 864776896805077020) (lf 6107127819) (lf 6107127819)) (node (lf 13893165191) (lf 105013292957716) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 9003074038853966594068) (lf 16040911055) (lf 16040911055)) (lf 3178845))) (node (node (node (lf 1089541) (lf 13825064995) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 8855256906177794457646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728709) (lf 882810542673657912) (lf 1728709) (lf 1728709)) (node (lf 16980598971) (lf 1099008059235991600) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155085) (lf 9297978747454954586128) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333661712) (lf 119859653066816) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12987084341976450596896) (lf 6789032397843495747592) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162371)) (node (node (lf 5570453523) (lf 12214255640) (lf 5570453523) (lf 5570453523)) (node (lf 16980123835) (lf 1004393985495842824) (lf 16980123835) (lf 16980123835)) (node (lf 1908965) (lf 6789203536828359393292) (lf 1908965) (lf 1908965)) (lf 3424567)) (node (node (lf 51129237069837) (lf 9298239962830412316700) (lf 51129237069837) (lf 51129237069837)) (node (lf 1908873) (lf 1004396186532397094) (lf 1908873) (lf 1908873)) (node (lf 111225898279995991999184976) (lf 8707908129171172032550) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178857))) (node (node (node (lf 1543577607) (lf 79170608758800) (lf 1543577607) (lf 1543577607)) (node (lf 15637880969) (lf 11677728814) (lf 15637880969) (lf 15637880969)) (node (lf 12618104422856248573974) (lf 909834889686761540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 8707773031077955321912) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1140973579) (lf 119856431841296) (lf 1140973579) (lf 1140973579)) (node (lf 169328549183508) (lf 131955220676686) (lf 169328549183508) (lf 169328549183508)) (node (lf 1925351) (lf 882780298319101960) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 1677893637) (lf 131948912230424) (lf 1677893637) (lf 1677893637)) (node (lf 1564847) (lf 990896930509520904) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 8707908114877520871436) (lf 16846250187) (lf 16846250187)) (lf 3547567)) (node (node (lf 10537312397) (lf 981884780365135916) (lf 10537312397) (lf 10537312397)) (node (lf 1053962173196812426) (lf 1062954526560845862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 7453367404769078444074) (lf 7986896979) (lf 7986896979)) (lf 3277173))) (node (node (node (lf 1122313) (lf 702640714760290320) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 9298239972726016966702) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191345281055680184474) (lf 1062972120894373958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 9003074065242245660740) (lf 974959) (lf 974959))) (node (node (lf 1187857) (lf 1134986279256850448) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 13745439023113) (lf 1080949679992438812) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 1004403881369075724) (lf 1728707) (lf 1728707)) (node (lf 138554573168874) (lf 1062930883168043028) (lf 138554573168874) (lf 138554573168874)) (lf 3293515)) (node (node (lf 1826977) (lf 1080969471201902636) (lf 1826977) (lf 1826977)) (node (lf 131405666967695) (lf 1062954526829281322) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 945857082320945200) (lf 8389599349) (lf 8389599349)) (lf 3383707)))) (node (node (node (node (lf 286727) (lf 10469269532) (lf 286727) (lf 286727)) (node (lf 6510092321) (lf 1135026961187029036) (lf 6510092321) (lf 6510092321)) (node (lf 131955422773392) (lf 134153237332016) (lf 131955422773392) (lf 131955422773392)) (node (lf 13872496543863466164280) (lf 1044946171204288560) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5033385995) (lf 8855220860888101011472) (lf 5033385995) (lf 5033385995)) (node (lf 62125695688749) (lf 113262180548666) (lf 62125695688749) (lf 62125695688749)) (node (lf 778331) (lf 1099000918718709842) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 936828446616682632) (lf 6442811416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 67623924949019) (lf 122607895044152) (lf 67623924949019) (lf 67623924949019)) (node (lf 1908841) (lf 765688905688498188) (lf 1908841) (lf 1908841)) (lf 3440943)) (node (node (lf 10537361547) (lf 119857237147676) (lf 10537361547) (lf 10537361547)) (node (lf 15637995717) (lf 860288693830090772) (lf 15637995717) (lf 15637995717)) (node (lf 1974385) (lf 882796790993518630) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 983075) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 102266258800686) (lf 15503581351) (lf 15503581351)) (node (lf 1810629) (lf 1004413779926663224) (lf 1810629) (lf 1810629)) (node (lf 16846119099) (lf 8707746006181656166450) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887580933094851559428) (lf 837748701971038224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 138551351017536) (lf 63225878470707) (lf 63225878470707)) (node (lf 876647) (lf 666607514862911496) (lf 876647) (lf 876647)) (lf 3227907)) (node (node (lf 14161191059) (lf 12885426200) (lf 14161191059) (lf 14161191059)) (node (lf 16913006778) (lf 860285394489851912) (lf 16913006778) (lf 16913006778)) (node (lf 7315742795) (lf 9002812825677532119052) (lf 7315742795) (lf 7315742795)) (lf 3326265)) (node (node (lf 10477894764999764770828) (lf 11677319212) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033081278475) (lf 860285396503117862) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507192107217) (lf 891806189405732906) (lf 132507192107217) (lf 132507192107217)) (lf 3342697))) (node (node (node (lf 4764852231) (lf 79172890460176) (lf 4764852231) (lf 4764852231)) (node (lf 90068884532267570048622626) (lf 8043708253324154880046) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51133398278171) (lf 1044942878508122180) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653533) (lf 8707908139066776682552) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5301723143) (lf 138548129792016) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 786518) (lf 1499191) (lf 1499191)) (node (lf 1089999768121016514) (lf 1062924286098276360) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457297)) (node (node (lf 85771907383428) (lf 131948912312344) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 1062972116733624328) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930667) (lf 9002758786880050085908) (lf 68727060930667) (lf 68727060930667)) (lf 3260741)) (node (node (lf 270363) (lf 1135007169977434156) (lf 270363) (lf 270363)) (node (lf 61028331806795) (lf 122606955397162) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846332147) (lf 9003074050948594499626) (lf 16846332147) (lf 16846332147)) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 837748699420786704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 8855301946572114755638) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 1004418179181199434) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 9003074085033454960744) (lf 2105583) (lf 2105583))) (node (node (lf 44533509398543) (lf 85764859985944) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653868811560468630) (lf 8855419053356566134862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876165) (lf 8707800026287440527368) (lf 1876165) (lf 1876165)) (lf 3408159)) (node (node (lf 10330320810210796666888) (lf 7084333436405832597532) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1459221259480481796) (lf 1004413776973873164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211051) (lf 8560117993903508357140) (lf 7584211051) (lf 7584211051)) (lf 3490127)) (node (node (lf 1826971) (lf 704556) (lf 1826971) (lf 1826971)) (node (lf 8191291231262545068174) (lf 105015708942384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 1098979471933243440) (lf 16980549861) (lf 16980549861)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 13087014956) (lf 1106053) (lf 1106053)) (node (lf 105563922071696) (lf 131949449314348) (lf 105563922071696) (lf 105563922071696)) (node (lf 12470512453668972421186) (lf 1004410480989077554) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615731) (lf 1062963868517138480) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476770955) (lf 7084369458605781860368) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 131953878499386) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827023) (lf 1062977068226936936) (lf 1827023) (lf 1827023)) (lf 8658034753)) (node (node (lf 1204243) (lf 819750793317302296) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 122610311200831) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1621357445551800420) (lf 828739301008605196) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3244337)) (node (node (lf 14698111123) (lf 138548935098396) (lf 14698111123) (lf 14698111123)) (node (lf 1630345) (lf 1004411578487455764) (lf 1630345) (lf 1630345)) (node (lf 70926084186217) (lf 1044926379994775590) (lf 70926084186217) (lf 70926084186217)) (lf 3473761))) (node (node (node (lf 10000343173) (lf 702640708586242064) (lf 10000343173) (lf 10000343173)) (node (lf 1515687) (lf 105564793733166) (lf 1515687) (lf 1515687)) (node (lf 1613973) (lf 1044940129259290680) (lf 1613973) (lf 1613973)) (node (lf 70926889558125) (lf 8707908135768241799218) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (node (lf 133053390700723) (lf 8855419045659984740416) (lf 133053390700723) (lf 133053390700723)) (node (lf 942187) (lf 9002677715489687502856) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 14161240211) (lf 13825064984) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 882810539452432392) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 8560117989505461846028) (lf 7181262891) (lf 7181262891)) (lf 3506491)) (node (node (lf 10478164982626875768844) (lf 1080959575597105196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175256455500754599946) (lf 1004410480183771174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011731837160) (lf 1062942977795948586) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 6715317483540607893520) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 1080959575597432878) (lf 102816082649227) (lf 102816082649227)) (node (lf 67626072694859) (lf 1098986074036666436) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549869) (lf 8707755023276515573828) (lf 16980549869) (lf 16980549869))) (node (node (lf 11745239183) (lf 8855364976076177129488) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 14630518874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 8707664918298619166728) (lf 7047258181) (lf 7047258181)) (lf 3375385)) (node (node (lf 3691192343) (lf 783712100156801052) (lf 3691192343) (lf 3691192343)) (node (lf 17248559289) (lf 1004384090159480844) (lf 17248559289) (lf 17248559289)) (node (lf 13429788193594314408036) (lf 9002776801278559600660) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591)) (node (node (lf 221207) (lf 102261024309292) (lf 221207) (lf 221207)) (node (lf 100949364644900102929465358) (lf 882810541734133802) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 990889780730806320) (lf 16577880243) (lf 16577880243)) (lf 3506553))) (node (node (node (lf 1188963496839159812) (lf 79170608922640) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 91277957943850287122169870) (lf 119858981978166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057693) (lf 1062972121162809418) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 44532435656717) (lf 85768349646872) (lf 44532435656717) (lf 44532435656717)) (node (lf 8120639543) (lf 9298239990318203011150) (lf 8120639543) (lf 8120639543)) (node (lf 7047274567) (lf 8707908112678497615880) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 10330428900450345582600) (lf 8855220867485170778140) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630279) (lf 1044957718492545036) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 9002893894868871446548) (lf 7449960527) (lf 7449960527)) (lf 3162451)) (node (node (lf 1826959) (lf 983084) (lf 1826959) (lf 1826959)) (node (lf 1712209) (lf 122608834625584) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 945863679390810160) (lf 8121147479) (lf 8121147479)) (lf 107212047745040)))) (node (node (node (node (lf 1138823) (lf 981891932828155950) (lf 1138823) (lf 1138823)) (node (lf 1876101) (lf 100067235512366) (lf 1876101) (lf 1876101)) (node (lf 16309248211) (lf 1044957721042681906) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 1062970465587003440) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 8043600150440423374864) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132681342992) (lf 1080966172667281466) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12987084341976450695248) (lf 1099005867393450088) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 17249050865)) (node (node (lf 5570207763) (lf 1080959575597105176) (lf 5570207763) (lf 5570207763)) (node (lf 12550758555) (lf 1004379691844468744) (lf 12550758555) (lf 12550758555)) (node (lf 16175145191) (lf 990868890009862156) (lf 16175145191) (lf 16175145191)) (lf 3391797)) (node (node (lf 8043618171440365453450) (lf 8855419025868775440412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613961) (lf 1004423673115541524) (lf 1613961) (lf 1613961)) (node (lf 70926084186161) (lf 8707691956389057855526) (lf 70926084186161) (lf 70926084186161)) (lf 3162467))) (node (node (node (lf 1220741) (lf 837748699420622864) (lf 1220741) (lf 1220741)) (node (lf 15637733513) (lf 864786794020339758) (lf 15637733513) (lf 15637733513)) (node (lf 65426781003847) (lf 1062972119954849848) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227619420) (lf 8560172056890246201400) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85771571798154) (lf 8855301925681393827856) (lf 85771571798154) (lf 85771571798154)) (node (lf 3825623061) (lf 1135012667536113728) (lf 3825623061) (lf 3825623061)) (node (lf 1892581) (lf 6789167505832317108232) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 1677893651) (lf 16107044888) (lf 1677893651) (lf 1677893651)) (node (lf 516143) (lf 909832137216704520) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 8707745985290935238668) (lf 15906726091) (lf 15906726091)) (lf 3408193)) (node (node (lf 14832345243) (lf 864791188308672556) (lf 14832345243) (lf 14832345243)) (node (lf 120410416439435) (lf 1004418176765280294) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011597586640) (lf 7305739408983605051434) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3457393))) (node (node (node (lf 13355835527) (lf 7600761199080276983824) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 1080959575597514798) (lf 128654538793098) (lf 128654538793098)) (node (lf 104576584825608357357895706) (lf 1004418178912763974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 8560280149878373056580) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 981863891657768976) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 16107044960) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906709733) (lf 8560117987306438590472) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 5838921751) (lf 10469343260) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 105012756086796) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 891794094777827348) (lf 139104396091621) (lf 139104396091621)) (lf 3162443)) (node (node (lf 1319067) (lf 12885426220) (lf 1319067) (lf 1319067)) (node (lf 131405666967755) (lf 1004418177033715754) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 882806686598234160) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485))) (node (node (node (lf 1187977) (lf 79172890624016) (lf 1187977) (lf 1187977)) (node (lf 131403384971407) (lf 138550679928886) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846489067548) (lf 990906280049344592) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2023647)) (node (node (lf 82209907429036952849072140) (lf 95660598984728) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4362543129) (lf 1080983765390327898) (lf 4362543129) (lf 4362543129)) (node (lf 16040927463) (lf 6789068428839538032652) (lf 16040927463) (lf 16040927463)) (lf 3309863)) (node (node (lf 6107144219) (lf 102265050841116) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 1099000914021089292) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194319) (lf 8707800032884510294036) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 2214830097) (lf 113257751363628) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192721) (lf 122609640030256) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 1098986069003108400) (lf 16577880247) (lf 16577880247)) (lf 864770297587589136))))))
set_option maxRecDepth 524288 in
private def p29907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1639d86c48d671e3c35947bf8f821efa3b6c7c10ed91c463e087108e431f4c390477f8fa61dfa29cc7e30a711ee63f187e08e671f8c399471f8fc61c7a3cfc7e70f3d1ade3f386b68f0b1f9c3c2477d8fce1df23b4c7e70ed11cc63f387308e471f9c39147b18f721f1a3c5c7b90f15062e3e5818a8f131f2c3c447758f961dd23b1c7cb0ec51c5e3e587168d971f2c36547738fba1dca37bc7db0ded1a9e3ed86a68eef1f6c3bb46698fde19a23d2c7e90cd11e8e3f686688f431fac334479f8fca19a229cc7b10a7112f63d084bc8def1e7c25e46f58f4a12f2379c7a30979077637a81dc8de31bcc0ee46ed8dee0772371c6f103b91ade37681dc83171b8c0c540158d6e0052359c6b300291abe35780148d571aac00a46a78d4e0052188c33b06210c5619d8314862f0cec18b44438922110a222c4910889111e248844687b7124c1ed43d989260f621dbc35f076d0eee1af83ba876b0d7c1da441d86c210727aac48d0945127e246849e894312342504f3f841e3cfa74fc4951d3d3c2e1068f0a9dc31a747704efb86ca3bea780c5dd1e013ba61b28ee89d630d6c7584edf86763b7a776c3651dd93b4e1ae8ed29dcf12547734ea3868e3a8a380c4ef0e010a161a3828487eb125c1fa4465892a11921e4c36507910f0e1b283c287830d941e043ef892e0fba1f6c49707d90fce24b83f285d30d1417442ed868a0bb2177c34505dd0c8e1a1832288470d9c21142e7868a0b9a175c34505d50e261b18388878b0d941e243c786ca0f1a236c49508d911a624a846888cf1254233446b892a11aa7a0c3631e813d4e1cc810e9ea3029c0854f4f82e23d363ca86db8fa61b6a377c6ef03b93d2e01983709e273c4c1b84f498e561e063cd87808e4f1f4c3934f478b0216da7a2c7510f913d0e2ae855f099d0a06343828103f13d06032850b0711037e06f80db00490dc61ad83709e7f123434e84a29e6f083c79b44a7891a129a79ec57d0af6133a79dc7950fa31f4c3e84f398cda19d432e4f37891a1a742518ee306a11c262988085097a09443d285098e761c22282c5090a0a1a1a76ec69f1db93a4e3d686c38f1e1b0a386ce930e193cd606482789e67152c05182608c7f1a2c2f3863e85130d1c1444f3189da0882797c4d70a313cb61428f2b8b121614267436d86b60db2794c21b010a094a1b9c26906e53c9e17b89409e4b135c1b84f23846e0bac11a4f219e42331407a8d169e4303e407e8ca69e3f00fc0a74f1d95b22b9c2388ade9e371a3431f47038686173c2e9832286df00c41b7437389b614c41ad821b010a00c4129870306e51d463c787509e3313b42f84f17807a088278ac4e50cae17c2789c7530dab1cec36a46318982130c3184f118aea0cfc14a80c904ed3c3e2ba85550b553c36348834e9e17123434c83ff09493c261ad836f89b60dba783c0f511913b260428ec89e0b0d8c24b83889e070244128411593e61554571410f822a078c0874f018272108a16bc33d05ad01be016836f00de3bfe35e874a9dc30ce47704efd805a0dba02fc36300be038c1c44efb81320f0a77cc3ff07f2230a77bc73d1deb1f9c3864ef38f261b9e3f186e69de3188c31084ce9ddf257c23989f08187085406b8112817f02fc00c80c29ddb02641e2435986820d62775c363042a044c02f80d907110fc624b80e307e13ba604c83c69dcf18a420f84689dcb12341078ee1094a3b8e3a187998f361e62770c20f06a53b7e30f818906293b762bd86869db712541a1862f0d0d3b662ee813905713b5e06b821502153b562258acc9d8712f4761855a9da713f402983828d7b1f7435e45bb8b0216ea768c6270d0d3b3e34f865c9d9b1df43f386d69d9718ec2ad4ec9805203d40584ec78cb6159a762c4bd1d871ecc3ed879e9d8314bc2ac4ebf863e07e275ec36f1d77156c75ac74d0f6b1f2c3da47039d6a1c0a75cc4c31d6f0c6415d4eb58fb61d22759c1ad01653ac626e803306e53abe10181dd09461bb43f387908da71ee4369475f8ebe1f6c3634ead82b217dc0ba8eab8c223aa636f879b0fad3a9e2bf85ba9d4b078c0f082890cfa0bb2751c58105113a8619e81570bf20b6430887230fce1f3274fc62508d13a7604b80b89d330d9474c45bf9d1a053a2dcc5b90cde16fa74dc52f0ab53a662a580a307893a36095812903f11be674686f887e3162c1f84287868e0a1a743c4970b160fd2004c0630049000e00480031d0d3a5e24b83f08e03138c2768e648d731ae43804e958dfe1d6e3c7875a9d271f9c3dd4e918fb61d7a3aac4ef04411aa63548754800f001c00084f9044d3a3e3aa8e8d8fb61e9a6e3c7db0e051d5e3ab87608e5f1ae4397477b8a6214bc6e346b18d621dea745c00900021ea627b83808d5b1ab43d44e898a3212c42f547578d5a1d5a743c52f07711bee3ee86fa8ecf138c27784e91cc50a0e1a382828d6b1ad43b34e858fb61be2382c7cb0e093a0e27c85188d9f1e5c2b5c7c10d9d159e2b584c10acd3a060b18161004929c62dd84df0b7924d639887e70fbd0d4619c8350925704b415c407980f201ec0124925925624d418182f7124924d64958a7105ea24d2495c30105e60bfc4954e7f8b4a16847274e7d89aa18242f54e7b85b60c2a73cc4c9056608d273bc12d004a133415d4e75853a2212739c05d00c207e2738c20f069d) (ReplayFast.packedGroup 6 0x1cb43ce4f7d840605fc2398f7d1ea9411e17e9046a0ab0bf40ab85f905b1045608a8adea0a717dc82587d70f321e0425381d108894146238847712c5413e2aa864291fb11c447e504d841205d2825c5f70c1941260ab81591389411e0ab9040826f04dc09981f8a08b250c23b88f2a087055c0ac8a74a0831a547d8c2091f6140fe00b801f018140f6103869105fe0d3a7eac343032207e273cc0e10afe3f52171ce7905c540ee34c85550c3211c4320423fa0762b8411f8af387f22b2211fc23f15c9236646c8b0311d20fec57a48d991b20ffc1fe8af291b323941fc88d8a00f162c07183f29e8b3d142f54f8182be401a18bc24d0c3e06247c083170e661cfa7f4cfe906e140ee11f83f7207208447cc4f9f8a82097a11fc3f70d3e3e7c81d832b04221a7c1fb823f06522a645708ac914962ab44fb820f0af20344126828b1f023bdc13b503b8d3e0fdc57088cd07f63e7c5645039919a2b841ff8ae4a06f0bcc45247bb8f3e1eea811c0cb03fe0fec367cfbd0d9e03fa7e7c15f0bfa077439582d69e4b3f3c07f40ed891a056479284a681d705f419d81ff01da06bc07580f30dc61b6c0b640ed8dd21b9436d86b701da05b2752cea515ca408c556503589ca17c2819c0490451402e2c5900aa06307c41775023864a408a817c2b709863c5a816c54904c1408e54c863315c20ffc811856713ee15543f18e17149640ae20790299ec2038c2c58f33204f0e441fa4ea59d4a2332812c1b103ae05b2752cae50c6602fc2b38ea520470a6c4fb4ea5932a3a944fb5021852a16aa7d0cfa1036d3fe630d817d062a3fe40d8501f8506095c740501d8562037a80dc3d70edb1db43cb418d831a052c0e6501985563b7a80ac15f2029405e09682b4a02b124419d85fd0556404e16b90118e5a19a2807c0cb0192294a7adc68f1eb5403606f8288a017038c144500983b60402803c5fd05ad40161f88f331ec1400e010814e9edf3dbc0d750018dda1dc27ffc46b03d63a5a7fec30906b23fee336866f1fe53fe637587369fef1b6c3714ff586761cc435b831502a20aa41754ff184560a14141867d1fe13fce11582891fe307c41764f6181c63d827f7c3711fdb02c47f5c6cd0ea51c1e12980490d661c1a7f4c5191fcf1ab43a54fe580ce088c28782489fc73d647aa4fe183d6044a7efc6db0e820d4a7eec38707dd3de61078f789fb700e47ecc4e904413f5e3bf87949fab0e1c1f94fd3819603fa7e8c77d0f22129a0c7c18d031e0092171c2e305713f3e2b586f08f771eec2d54177894e3d340bb4fc58aea03243c887971dea15ac3df8f111f8a03fa7e6c55b0f6f1b343db4fcb8a5216da7e4c57907ad175e2eb86869f8f15e413b4fc584d216aa7e1c03f04413f062948f469f7f032414880fe9f7b11dc34784a49f77150412e423f8b02035c2de823f02253ee635185bc847f08fc7514fb784560bb40f88ea29f6b093418b4fb38e761e8a7d8c4a71e9a05d27d7c283051216141304fad80ce044a7d5c34f1ed205d27d4c0d107b13c2e23b8f0a9f4f18bc2364fa58a5216f27ccc07f1f313dae03f80c29e17080c1ff829b01563c2c7b5879703b215ac07f4f758ae63dd27d1c01b05713e8637486db02e13e7e2948edc9f3b01fc0874f9b8a5216e27ccc0d902253e5e12f83229eb73d6c2524f95832611aa7c9c1eb02193dfe1cb81129ed7080c7bf4f679ed616aa3f1c61b0fc615d412687bb1dea1cc47b382769f230674317846a9f1f08047c34f8d9f023e2e3a18f898f32129a7c3c69b06a13e1636887429f07035c1434f818d3a0d427bfcf0b1efb3bcc0d94f7b8f321c4a7bcc69d06a23dde77184a49eeb032c1eb4f73813203027b8c62508d51f163a287c49edf1b9c36c4f6d827a07327b5cf65094d3da636f87429ecf076418b4f658f321f0a7b1c581050d3d862c582869ebf15e413c4f5d8d621d3a7adc6411eb31ee43c94f578e861e6479f46f58ea21bca284c5090de93cd66f68dab1bbe0dcc68b4f2d8f3e1e42792c6b70f213c3e1c483a89e1b084c1ac405780aa015c0fc4f0383ba1e8a77ec57f0b693b9606581009dbb15fc2de4ecb8d1e3b2623b8f549d7b3294667826919793abe6908e2304d236d2752c5550156348a750ce9d0172036c1414e89881a16e2738c581050904e609c85dd05751fbe3dc86428fdb0fdc053810e85030d1c140470984361c223f5c48d1d5d1fa61ad8ebc8fcf135474447e5868e3cb2037c35b00dd128e34a84a28fc71a3478747e189b23b2a3eec3391dc91f6e17e8ea08fa700b479246238c463b723e5c33f1e691f1e19c8f0c8f830d6c77e47a98a6e3c0a3cdc2691d911e3e0f28ea48edf0d743d4435386720d4a13bc33f04ed093e10d824e84a7086c129425584360952128c21b04a1129624684a486ff0d741bf438386ba0e0a16cc33d05b108a610c8228844b086411242278432089a13cc33f04f10ee61af83b885ab0cf416a42d3867a0b4a189c33b06251d1e19c8e70869f0ce41a7434d86720d321a5c33906950dae1ad836a88370d8420d438186ba0e0220bc361082d10661b0841888bf123c22f43d789260f5a376c7470dd91d163a387448e731d1c39c472d8e8e1cb2370c7470dc107763cd81dc8dd71e6c375473b8f361dba368c79b0da11b7e3cd86de802b1cec00a471b8e761c6a366c73b0d99)) (q (ReplayFast.packedGroup 6 0xf1a85dc0870161020e04186a6a17316642ac50b789f2012411350b5810e14bc1dc50b389ee012c1c04759883a1d643b74f298a6209a479450b189f240ca37dc4f70a311aae37d86aaa15f0b6c15c42a3844e0a8c38bc7170df942b601180c0a1532d9430650a78f9a1842851c023017940be35b873c824f049c2e5841c97f32ecc5eb4bcb852a089a5bec6970c1a2de61a98b658e8a1f62026c2190112013400a4b5d889610725acc34306822d6235cc6b90ea52d561a1834518fe0adc2618b551e2e2df25aac343068a0adc2618c7b16ba0b1478b8b5496bb0d0c1a282b5056e130c26583470046098c2e08b7917f22d7478b8b6896bb3c5c1ad805904322d945ae8241048614c458e8b750fa613e437a4b7997962de41a18345205d2f2e63d8bca9943121c4ab4bf997f2137426c8b69212e314a5fccbf909b631fc5be90971941426600f80bca12b006c05dc023017541fe1b88eb50ab1325e024827498ff0d0c1a2909880db01240b5806c97f30aa45fc4c7b86860d1480b4c6b8a621f8262ec44b0775315e27b804b0a2e01c41fe8380988713dc2cc85168eaf01c47498516862f0a2c18b4003879a000c3ab8e8a947b0a3414b8a3c985713dc28b4b938b7a04442d280f911ad2c9617c89a880b32c9411d805884eb00b413a4b51805a03cc13ac3711dfe01c202cc27500b22c9259bc02d0ea61d2c36286ad00e60bf47974b2186860d1445882ab1145016683f8c6b0472425464b823700b2309c6218b3700962c843d686c316a2009c01f807302d62e4a5a8cbd717e6309c34286731e62315c304822109d2314c2db859b04ce285a590d095188613dc11b8c2718d614643048c5709da429a02cc237212a0d141a390a900b200b45a890ad18562c84025807101ce02f400f8235097e08825a8c02d212a08dc01e90ad164330ac5f78b65009631ea02cc239166601642768221047200fc5908c5d057e2cba02cc23916662d4463f90a300b23fa25a1cb430f59428e11c802700662c8411084c321460b0459750a98d8a1ebc11c90a9004e00b402c82371e6231fc79750ad868a0d0449250ab846a005c11050a98d8a421e3a983709937131c2b44c9786860d141a3825d210e096a635d0a9189e136c64b84dd18d6326a854c4d109ae1354853c237184e08845fc803f057e2e4a852c7270dc542063428673210115862658560a1470d0c1a2812d057942860ac904b21373aa40b8470d852a408438687caa113163c28b5081874a16f283fc345068224941858c369f13012c0394c7f96a218245994c7b81e601c2639c4cb0be131ae1a1834121013186025816b00e531761a18345068e0adc15a84c9004208d25fcc343068a315c84c8c14968f02140584b3b8e920dc202cd095068a0d1c27884f7046a016459d4b438ea20dc259fc54b0146098a569c59b0a2d2a3e3c087a2866f14c437b4275866e2c9484a839f16760e640fa868507e6109c217909b16862d1c8448b3f04ea3b5253bc537077129ce8508a7c866f2c9484a868503ea0e641f983372136422219bcad307320e745929095068a109c217909b14e609d46308c5d089624ec56d8a7702b241542fb907e84eb2c9484a81f50d0a0fcc1a2834104ea2a9c49d8ad715b62b0c53b8697040e41541e68f890e5509d6592909503ea1a141f9833704e929ce6358c7300ce1a140fa867303ca16f40898bf901fa16944654337879a31ea13ac49106860cdc1a2834706822a8c5628a8f14e62904564893704121a540c4861f0bfa057c17d90550e561c8c39381dd0e7a1e8413a835298f731fc2258c7aa1430be417e8aac95a724e41a28b25212a29d40ab8341154a081c1a18a9121362b340c4834714861a140fa833707320fcc5698ac1214241523acc6b10eb14286395909f892603440ee509d907a0bec420509b8cf607b4213842f08d142561a283470a17142c0328234a1130d141a383c10786421e263801f04693eee29f8ee8978f021c0594bc38e561b7c0b84bb386860d1c8434baf86860d1c7dd4bab89a62e062cd855896b3071c1964b25a12a2f2c8448b250cf60d0c33983411e2e0cb427681cb0cb92c965d58bcb178e2e0434281f50ce607945ac826b175e2ecc1208243164a042c5e185b701e6166c43e508986860d041974baf86860d1415f82c5175d2f2e1a1834121120cba5d7cbcb175e42662e982b6a113425c1a181e503da0d0432d9088a12f13a478b5095a12a0d0c1a0832ca12b42441a1803f0cf619cc1a0822109d2072432e832ea1271edc0595091807e3cc2847c0850165423626d87e8a1170d141a0830aa11307341965087812e096a157c2af0ded421627b804b0705420e27b8f2ea103195c197507f9e92111a810c575204141f619d861b0f3d176e391873c8baf176c2eb42d58bf20aac17b82d4a0f7186c32050798bda17bc795507781a23f2283ac66d0cfa16da839c5f702b2111a80dc20d0196406c2535071809200b40398eff06d900260fc8137001141be2fb81590d2a08240b886d70db61b7c3be87950fae111c253861106ee0fdc28783a8a0db06743178468a0d7034c06a80249f0b3e141a9506982fa186c18a50678d1e11c42524fd3841a0fec7e950658bfa057c16c5063864a3eba830c1590bee111282fc7270e69417639987a4a0b73d64321505988e22b6a82bc4a720aa) (ReplayFast.packedGroup 6 0x2bfc1fc8af087a3125424b83d109f50f3e6038c51092a3eec64c84db22262f94298821b0d060fdc33885b5000a10a46458c3908722e84019843119220db4026843f0e961dcc3a7878b0e921ddc08f835b1632122c24b83cf08261bdc2e4840109321e1433484fb8b262bba200c48b092a11e457d86390b2619a21e7c43f096213ec1bc841d089a19a424c859d080101363a9874911f630e40ac8005086232442148c8b092e31947a08bc504320f3c225841318ea17ec0268783088d0f3e24b8c651e822f1410c874f0f161d243bb8e910ea623ec61c8159180e31440028439174200cc2188c910852322c08f835b1632122c20e84b70b92171c22387830f02013463a83b50776033c1e7808f0f461bb424c81fd08f5013624b8f41178a086447d8c3902b2301c628800508722e8401984291916047c1ad8b190916444c5f28397009a2d2c0b480490dda023400a4413987200142188c910852322c6038c5106b61254225841318ea444c7dd8be5193214c426d86f69873125424b8c3922013aee3058c9f8fa21e8261cc005086232442148c8b092a3b5232ac4950caa1222603c43500092bf687380709293444c63a478587a2126433446418d321a3c2ab463780a613f41c04005800a3144320842f1922109c64583991906125424b8efb18ea112c24a84970c6e2b0a320c00518a20e7c0028c51169610bc6488b7703ee079c0f78437174207340d683991906043407a885c8c6f0f341c68c6488bf043407a88c2800b327c22f8033174210ac64585c300622ddc00284dd092a125c2198c9106d61d243bb91030839117e64f84dd06d223ec1b887530e9e1c6c3d88afd129210442e18ebb027a047c89285eb058a051461c843d08be1a0c0fb86910d1a18dc64c909709d22ddc1108241046e00645a58bc5180e0a2407990ed0549117e1b887490eee106c3a9846f0c3218cc47d81590d9a2c6424584950912072c5bb8ae104123d540458793030e11643dc80b318ea1904134911317c9022e1048f550f2a1e4436d87850d6e05d422f808b01d202ba892c8fb193e25242e184dd06e21d243bb8ebb023e106c09e841106d217dc21e846f058a179c0a2910f2247082434a8f55223f3cec308510f95c6121c4c84ebba21e2e8464f894915fa179c2198c9108963aec63a510f993e25242e18afd09ba0dc43a787b10bd6447c225863b221e31d24a4cc9f092a252257ecc9f092a2bf44a4cc8b06ce3c0460f842b129144863bf86e295fb327c26e83710e921ddc2e1841d023e2e8457e84331921447e6488433174144767a78f5495fb23ec64f84dd06e21d3c3d885c30e921ddc20b841d023e2bf464c84dd06e21d243bb85c3083a047c86e8ba095fb11bc26e83690cf219c424a854d0c76197457e85eb04120c0c34a8ead00ce41ba02dc05b1e09326e25f8c9a91a703d41e688d2a237196c244511989920ae288bc041044131ae1348c6aa22b007c7915113892a125c051854b079144462e982baa21f436c64c510b888210fc1ea83d31e0525261618ba091f7125447d89490c6612240d08433085e10942188ba118a2322c64f803309ba047c789cf130291252649e88fb1286121c4798203092a24ec0bf8949221632642378659193e10cc21784a1174231443c8879300663c2439886e705861d240d98c1f1dbe371c4968f2906322f92885c6830ce20fdc2da910b127a44361fc893ea217125c49b40cf819a033c35351098fa218424a4c9430cb623ee47d8948a20f079c0f79105a1ba425c0e650f189da3c5a47dc8fb192219e40fb867103ce07bc8788ba1220a197484b824116ee0734603810b169606b40798836a20b43c45d08c9103ce07bc2768f1716ee07340d688f2a207112c880cefb18e943fe24a90dea1fb0c6419650fb88e624ea87bc2ef061543c633c867121ba2546848865c91f723ec4a48c9f18720b148788ba0929332444a4893d129b11c44a14949892a24ea47ac8f512a2252423b894c92a311cc23a895091f7324447d90f721eb13b484890f4a1ef125447a84ed1e2e2ddc0d690f891f7324487b88faa1f310e45d048fb987219c40f384ed1e2e2ddc21c8ba1035a23ec180835911e143de1958329187207cc33f85ef0bda249487a82eb02960aea87ac1e703de3c5c0e64ebb892a125c77d83c11d320f0c86d8b770a56131c5f2801f19323c141348c6506ba136c75d836e9f8f03447e350f3892a2b342388ad4a1e319e433885e121df437432e50ed9f3e09c45f250eb8d0619c42db50e9918a125c56783fb1581439e36586bea1cb3d942d6505d8c3e417480c406f809201ba871c4cb0ad104be0978422a1af435c5bb50e1825a3c7a86fc3671e01435e86f84d706e21d243a9874b1d0a1b1435690d721ba2d5c8708b67048208dc5b08b1f16b613e40248bcb8a2e2f2c03850e18c122dfc78a85d3057e2d8a5b6cb6d1e822d6a86fc03316ae43762748fc2a1b7125424b90d98a7e0f0286bc4d7092e420c5b68f411d062d6a86ac9f308e227c2321c68f0c85434e29790d189b641fa47ecf3b0c1923d647a88fd11ed3b4634f8ed0a19f3f9c28b4f9383be3e4a866c053044d404e2fc901298bb021c62e50cb896e1072863c541218d432620d800d07053b1676290b8a18f0c6413050c58a8215a2861c5410ac9430629f83c4a17f0e642dc50bd8a96))) (q (q (ReplayFast.packedGroup 6 0x126c35b8e7d0dae05d20b9c42b072e317c3548c6f0ede04861e683a518f9033621580cd01e62ffa07bc51900e618143038a8f20c1033600a803109ae0dc43a986cd06fe1d2c3568b15091602bc0d38f2f04ea181430380471e05005626b80450829004625b84af0c8210b40098031000a135c245849706e21d243a987770d9a1ac45898c7902e62d0400a8127082e1074008800d024204941be8577019a2eec7a080f706fe0f6c20ac0e904e90f6e80083d686ff00c40d580f1015d03de1fb83a8819b1d2474280312162089c5058b3701a23f3a00acb130062135c1b8874b0d5a1d2474286a9095e122c24b861d089e00548598c5b1e822eec02490b1044e41c428c82750a2e17e42ba81570c0e03a40788f02802b113c30e8b130062135c1b8874b0ee61d243a984b906b6122c066837f159e105400a80cf010a03da00ac497082a2d2c00a8c5b00923d045dd40f78aee2c4c2458ae10c0a181c3d187a50e76077429c83d701ee1664203437f8eee12dc090841b02b224f2066c577089e187401884d706e21d3c3d887530d9a1d243bb86a9096e11c42f586050c0e1e7c3d187910e7603341ed837f08822dda066c1d3019a2c64253437f8e76077424d83d682e710b43588c79162619040098031000a135c1b8874f0f621d243bb86a9097212dc257835b0916019c59d861d089e0e5c62d837f0aee2ddc20a843f0882033c0b984710bd6181c3d183a503ba126c6364173891624f457086090c0e05cc370c6e10cd12dde25b84af21912d2e20a837b0d4d2c66018847316310dfe1cb8c5b00ce2c4c245849706fe0e04220804f074a31b4562893709363fdc0b74b3b8062135c1b887530d9a1d243bb8495092e10740088117158600dc24a83a518da053c56b81a116330fec05746b18c8210b40098031000a135c1b887490eee3a4425b84af010e112c1db8417083a00343588b1916a60e5c1d28c69079a321a58cc74b0d5a1d4c362803109ae3cbc28b8a0b00e61a4c57ec3032141252600c82608ecb125456b906f12751ad636b877d088d1ac62168641002600c400284d706e21d243bb874b0d5a1d3c3c584af0a3212dc225841d022e3c7c0d085e708f9004e21580051892316462584d50b862bec4a4844b06be31743b286b50d621bcc009841c95f7125c27c84f715e32edc7a08c44941706ac0788afd015d252629790dd18a923ee22984511e051de624b8bcd1e8231a2097c495025d1906320842b191119062168c71000a32543208437189a13541b8874b0d5a1d24354860b162e122c24a84970ef2182447d83a5072e320463183cd126e2b045618ac507020564104817108b2013c7fb48fb885a001464a8641086e029c62684d506e21d2c356860b03ee079c24b8b490a2e23ec1c88c81021a3be478348fb800a10b464a84d50c1631341b8874b0d5a2d2463183a900961e1624b82750a2e039c2c7840e8ef3001430584d50a311d8e20783a88c8300c421b8c4c8c17125c27c84f70b8f2f047a08c628b3b0e945a444fb9d222cea25dc03101661b3484344ad8a82158a255cf650b5510b6053800503ce07bc21c8b9f173207342568ba3095613ec2168b9509ae00c41b884bb0e9113ee5cf80a703ce07bc0e68b9d0896125450590510cae283a255c439173e2e642568ba309f61d245cf80a703ce07bc0e684ad1746195c272833308522e742558b8d0632164e5c28265171112ae22581270ef21d8c62e84ab0442009c0208371172913ee05381e703de07345cc84bb173d13ae22581268977195c3bb8e91066610a45ce844b18ba049c29b8b8d06322e12256c495095a2e742e8842300363cc2256c52f06be3174748874906de2e54275911688272e045c444018ba6013609682ba800b001487c8401180e31440268b770062001425d8c910852322c08f84ad06e21d243a98e910eee1b3420e8413096e2f9462e8948895b0014200804d097610a4645811f1922301c6288b77095612b426d841d19321de43b18c5d21b631d225dc431000911e62768402882701345bb80850436301c628803106b6001447d81ad023e423c05786a704d201a464c8b4b09ca100e01c82208803301c628804d16ee00c40028429086210e46458c911742112c0d68c752226436c5f28c99079f09a48478feb1e1101360028431192210a464583d118ea112c0268c8307a231d41e7839118c90f4624a84971df50f3e00284291916301c6288439174200cc2188c9106da1d243bb811f083a12ec1ad875318720df41bd80150102172425684b7024e307c47d8b19091602440478be5079e431c64c43cf8e9a1ed43a7878b076a11ec23c81fd0c72442a1dac2090c82442a1bec495092e2b0a026cc0718a2001421c8ba1006610c4648836d0e921ddc74884291916047c026837d18ea112c1e6841d096e0ed21becc0718a2001421c8ba1006610c4648836d009a1d2c3b987490eee1d4c47d8c3902b210a4645811f06b62c64245911317ca086c1e783d109620df41bc841d002a113c04486ed0412081420143d1879e301c62884951f76326426d911317ca14c410d868307ee19c42da80050852322c61c8439174200cc2188c9106da013421f874f0f161d2447d8159023e0d6c2f08b190916125c20986f70b920f44200847b15da07f40d280cf0dd910062458495092e12643cf87cd0c16) (ReplayFast.packedGroup 6 0x10cc5ab437d8b362d8219bc21b09a60cda028c6790ce20df4028895100a20df400883d3082e10b4341867903ee07bc0e38f17046e0a2419a83330982130c1848f1f1256008c7cb442d96e62dec31d909116fd105e84884170ce2079c5bf81c706b20cd220bc67103ce0d64216863b082e2dea216cb73082f071c19a441585720c8a1e9c05106fa0f4a209c2ff07ab05c47b4834e87a71a0c33885b7007e001479883d307aa30445f8860915d10f560f3867106b20f542cd8ca3187e182450d8299157d0f561ea84951e390f566498c01192a30d42cd8609160d0f4e34181f7046e3f0c14484d10982130c2778241025e0f4c6498c01178231345a4859b00922864533828d04e90f4e0fb86830512125424b83c107a60f54209859b1e39104e63b844b19190f565078b01051e29721e9c49517f602cc5ff405186fa004400286790ce2125424b8b5701ee2e8c5cf84d307a62e9432e863b1df62e641af852f106220cc56e844b173a3c045c685c5097a1ed402843d3802243c45ab437d8022437484b8b568167112c56e40118022436c0089113000a0f4c26980b301ee2e1410d853106fa1094218842f173a2e945ca8361082d0df6059801122262e141e98005173e14c413480f709a60df45d28429086a2e745ca836106de1d343da841286fb14c4134821b080218ec5ca8427173a0d841ea40b387a6004421980b283573f9c79740b3886e00142699113016606ac5f08bd906b610ac5ef836f0e9e1d2c3d886ad082a170c1be4415800a10b479743db97b63d045d3437d8c7617aa0d5c269043610dc00284d3222610ac1ed842d082a312c1b0837d0f6606ac5fa4415800a10dc21583db085a134c20a85c12122323c2e58373184a0c34026442d800a13e427b90910ef110561ad8531043610521edc5310436134c1ed835b0802182c64484178b86105637a836e87b714c4134821b09a6312c57d83db189902ce21b800509a6444c215909101662f646258afb189a316410d82690a620f6e1b0863b07ab170c76140b389a6444c1d5803106e21d4c3a686cd0f6a0f545f08be9016609ac5e740b3892a125c3f0852b0792020401180b303423c7a1eac03104d210541ed853104d2021401884d30916125424b87e907aa0dc431c86350bea1d243a9874d1b8e1b343da8f2904a2423c5a390b90ab20cec23a8477019216445768fb31f910f6e1ed8c94882b09a4018842b080232242e183d488030d6c6358eb506dd0f6e29884d30fd20f5431985c11e310f56298821b09a60d6c1b887490e9a1bdc3da85110ab10f4e0088ba3092a125c1e084c11f850ede24b84f909ee056a1c0c023029d0dfe3a986cd168d0df62988dc70dee3ca42e585c3061a305c2008c58835731545ec8531170105ce096814e8117135c0798fee80230044219808a82bb125c025804902b7319c7a08bc88243150413040cd841e1a747ab8352811700445cc80cd01162e6c1e68b9b014e001434181f70ce2079c24b8b93171104361358b88811704345ca8031000a135c1b8874b0d5a1d3c3d887530d9a021c07b846f092a125c2188425174a2e742e1808b0a2a17ac2c78633081e122407381a1015d022e5ca803109ae0dc43a986cd0e921aa4043835f01ee2c2c24586090c0e0e94591804b21660e0c1ea84410eca2d2c22c84571056202c3f5808a821b0e645cd83cd173604341cf8b22821b029c0fb81e7092e019c22f40cd972e03341c68b94819b00145cb803109ae125c7a08b8301ee0dc43a586ad072e2c8c02482750f0a03d45cd40518aae004e2cd8b888023029c00281e703de122c24b842d00222e7c5cc8b0b039a2e941af808709aa004c5ca803106e21d243a9874b1d0a3a4436286cd0d5a03dc02883bb097214cc29a80cd172e3d041cb8b83164601241bf86a71e5e01cc114815b0c0a182430386e102e103365d28b9f172a135401883710e923a4404380a703ce07bc0e68051077614d429984b9076e03dc354835f079a0f545cd810d019a0e0c02583a51645033626a803106e21d241bd80cd0d4d0436208843c819b057407b84d500620dc43a586ad0e9e1e2c585848b092a2e741b38f01171a048c06685f71e5d033622287830efe1bb43d081ab093a11ea028c0f709aa00c41b8874f0f621d24354835f1616122c24a844b08a22e741b38f01171a08742e280cd0c0a181c37b8533075a1e8c3c0810d088611140288380821b125c5758473133103de24b84f909ee2e0c7a08b96819b17142f5847108ea268a00ac99508e62b82009c427173a112c1cc8b9b014e07dc0f38495092e0e341cf8b97164604344694011886e190421680050cf219c4215801306b6135c0188011002a31bc63c85c306e21d2402786f721ba197463b863b1061013e24b84f909ee2eec7a08c5a802b00c400284d706b610ac2458497010e033458a8c8f009e1f4c00a87490ea61d2c3548e851d221b1436686ad07760ee41bf845101ee317c7a08bbf09f20124858822720e2146428b85f90aea055c30388fa81ef13dc02583d301ee0e0a066c03109f63172027c00509ae10ac5a2839706e2317c3a48e9102420ee2008c641085a004c018800509ae10ac2458495092e12bc25b8011162a31bc64780870a6614d41b887490e9e1ec40668b45072e317c0b9804f00a20e9463e83cd15862b1449b845308e2)) (q (ReplayFast.packedGroup 6 0x419a25bc203036512d614c829d10f512ce34a904a893b079c0f784870399126e34a82091fa2418220cc49508e62b321dac11f16b90e0e24a85d1084505262e985f081ef10d4287801309da03dc214800f00b6312c08f8239167200ac11b8c2902d6318436086d302923c5c5b581ad0862313207bc38305e210641da805b09ae003c027850f002608e4019811f06e21d4c3a586d50d8a1ab46308519163e10c407b81ad060605221c1c3b5001e0e0c11b8b668707106402d800f09360e0c11c8b348707013c26b850f002200bc1b8874b0d5a146428b86930ea61b143a487771d221aa408f85e100ce012c8598c57070609d42b9904b019610c43eb80f70e7611ec1eb449b846e003a20cc3b500b6135c21485e1001e013c2878b71002200bc1b887490ea61d2c35486c50d5a106428c85170d2608e45a2804b1f120e0c830844fa0961df43e644198a1e0044017805b09ae0dc43a986c5001e00bc630823916890f6e2728f150cae15821dac3b500b6135c007850f002600cc1b887530d8a08dc11c9097169e318461f43b5801e08dc1da43b78d2a3df21dac05b09ae013c287801300660dc43a9874b0d8a1ab428b8c430b362ff45f88c61074a2cb2007c50f001e004a0adc0190441003e2278bb70a1e056c26b83710e961ab402784191782003c5e4865b2112159a007c3db177e016c2278bb70a1e056c26b83710e921ddc1db8419178210c45e685c3083a126c5dd845708b2106c3a687b50d522c341ae804f0a5e1bdc007876f0a5e122c41583b51015126e02d835d009e444c86d8ba7066e2f2220cc05b089e2edc287815b09ae0dc43a986cd0e921ddc74883db177e0edc5868495092e10645dd91130786436c77d8ba701022f245ad82691d6510662458495092e112c20c8ad7083a2b0c25b85c9077624ec56d808f04121a54885447b8896432c62e444f87320f6c5df8435179a170c26a842f1782016c1ae804f092a125c5de844f1776444c1e88ba716b6086c1e090db0a562f241348ec4889f125424b83cd08962b0a1edc49506ce3c045d8842905862f321dbc495023e04745df90df1761056e019801281ef30d45a480898056318202dc05b09aa1de426b844e80b7016c04487790a1e004c27d838d1771022621a805b80b612f4214805b097a125c2998f410a1e004c29a84251781016e287801301ee0f6c02d8431076e0d6c044849d0fa61d2402780f707b608742e586f70a56125c2998f410eee12545e084eb07822eea07bc4970a663d041db835b011212743e9874f0f161d4c36680f709da174c24d8431178217c43198391177a11f42258bbb22262e9c78b865708f61e6c0ad449b811212742878013076e0d6c3e987530daa125c2998f4109da1d2c356802b009e06840a284b5178219540ad8ad3096503de208850f002604f43bc843d01121274287801301ee14cc24b8f41076e0d6c3e987530d9a00ac0a2849b0a72056a24dd09721b611ec5dd84b3010e03cc05740f78a660edc1ad8089093a1f4c3a986c50daa143c00980f70056052416281a1093614e40ad84e90cb60cd411083090036446425c4539892e14cc7a083b706b6022424e87d30e961ab40278ad3175914ce2878013177214cc3bc84fb858a13ea29ac779027a1254237843d06ce3c0416183da8a672ee41db835b011212743e987530daa143c009802b09da10c463184b502d613ee11b849a896b03dc0a481ad1e2e11ea0adc49702b512ce24b8bf71e822eb2227c435076f125c57840f7823e047407b84bd0bba0f6a07bc495022e047c21184bc81130e5c044405b85861de2027c4f109f213dc027849d00b613e427b804f093a022611c8bb8809f143c00984f709f202243bc853515f600b429984f5095212c424582c306e21d243a987770daa1b141ed90ff097a013c08f8576809f13e427b80890ef20b0c1ed90ff097a14d457d802d09520dc43a48777096204fc20e816909ee13e429a8afb01121de409f80f70a66059c24584f5096200b425483710e921ddc16183db21fe12f420d84470f061bb43bf874b0d5a13cc22c845b009e1e8486d8607076e165c28e43db892e13ea07bc02d09520dc43a484b3096a011435380c704e9022627b84f90a6a2bec016853309ea12a425884b3096a122c24b843901ee10c421483710c1612f43a4811f0eee106c20e844b089e013c889853902d2059c22387830dda0114353808907b514e627c84f7085212f4218860b096210e407b811f0a6a2bec01684a906e21d243bb841d089e106c3a986c50daa14cc27a848b0a7205222bbc41b083a05240bf853980ee01cc0ff8047008a4484223453589ee13e429a849b0a72143c16280128a6b0e3429a4539886a1de229ac4f709f208dc5dc4533892e2c447a08b0c8a2b1d343da855689f730647a08bb0897b125c5df8f4118bd12e6782804300e5127624b8b3d1e822c9a24dc497185a3d045da447b892e2db222fce850d75110601d844088a7132c26185688883071c0a7443f812e097a1e9c6c50eb9014686b8b6a80270f4c878841707a6004c84b8ba28027105c02880131729014621780508027105c24b83d3092a2e9477d8b990a5e0d7c21f800509aa03dc2298013105a1102229c54d21d51106379875106d510fe24a85c30b8a2e7486f8b8c885b125488d4417886601421e9c0510022) (ReplayFast.packedGroup 6 0x19bc628858d01b2310c32e846f0396259c100834f0e861e642528a10941f3cfc504cee30e8d277634e8f8b0e8d0f9e749807087c7090443e8a1707c6279c1f389dd01f203f465549dd89da244418489cb02ae0cf443e8241046e13bc26886770cde283c207858b162626dc2f386070192286432e832b064e11bc4b389d9142205f43f543e3942e21f4120823705e213bc268829104161a5c1a787430f320f8c2538a1087cf285c2768241046e2f7c28c8c1f0bce28621f1c0fd19ce2d7465d408b87ce0f8c03f83e3098212fc4ee810f17061f7433785a309de09f411589251c82338469c8dc3010a022a4eec4ed0cde0f8c2d185a50986130425f803d0fba27746038b83050319dc337828093bb19dc33789e9052626e4140c22b04fa0a0432e81cb065a277406045a3842a0d621f1c4ed0cfa19bc2d185a5175a0d640f0821307c6019c11c82ed18d225a45098913139a051417a817687c713bc2768a090b4a13443ee8c79180e103c1ef83e3164e18247208ce11a72390c643c0f31907012c13a4c7990fe318c489822b139a0bd463acce101e634e2637c58b081d31a61d28c06964f399c6a58cfb164e39a2630c9e9185b0a7443f4bf7860605146b84a0989da19bc01e8a0904722f045fb4c079c9618247354bf78cee19bc5fe8bf70cba072c7504bf78b4a27ac61683a51cd5282633784ed007a130c3ee8a0917830d640e280be941319dc3378bfd045609f4140865d039602e419689dd8046025420a428184fa19dc341866f0cfa0cbc19a8191038a301c14043e7898212fc1208bf706aa28244ee8ed7021e042c1f3858c93bb0c24120823705e2168c27684ef09a215b44ee846f18c2318c5e0886b10da20e419f85f91626179c4408481064e21ec43c886f091a08247aa861f1e592f0614a8bc111fe179c4dd89b5090e26cc4ab8c65828a41ba631c87f052a26e2630c5a509da13bc261826f0b162f045e485e718c221b4440832710de0adc20782ab1c6931862d2840f141d2f261a4887f122627344ff8c6102ae124c195832712d22f244ed4a0f9a8a03cc67749dd86120d24120823705e213b427784d10a3231844ee8b130bce26ec14a888093bb0d24276851918c2169427784c30cee15b4137858b1782179c4408a01139e245424980cb067a055c10289dd064a25ac0a281710dae1da435b83d702f205fc1d5846b141d27764e782b713ba0aac66b80f31a59318650d8ea510fd28265fb834914120d5410f8241046e317e26084bf184a163406c8c398816044a612c4c1173e14cc04b83250181282610f8241046e13b462e8bdf0a32307c5048c39110128262d284ed09de146460f8c25122a286c21e8411142a126c5044c5d838e02ec0a74bf7848208dc26084bf0cfa2fdc5d6810f1706316e5cf80d702160c2c0f0821121fa0bba62bc29d10e52fde10f8241046e169427784c109a212fc5fb80e718a216342058e5d1b4a325c6774c43865e0cd405a8c4298a313142608683173e035c29980970182310e0e28fd51d020c2a5fbc241046e13b45fb8c1f185b30b461cc5e710fd30b614e8c258bce3a9260fc4ed09de1344589ce671b522c4c67d4c19828a07f47d04c0796ee0c8a5fecbfd052a0a4c4384bfd935a0a744354bf78cee19bc5f4c9eb17cb19745efc1cb017d27ae4f5829d11012f6e09b84229797352c0798cfa979305140754bc581b2042a5e0ce671b52352c67d80f316d92efe11582ec977b0f7c74c4bbb898212fc3428b8102161b0406b858c97731b2c37e4bad975a21ca5dbc5f90c212ec62fc9010975b0a744ef49fd87f627f25d3ceff0f812e8679d84a6973f035c1414b9d8f2e1efc2d34b998ea2202a5cbcabd0bce2aea5c9c291136d2e2614c828f147d2e1604b80bc9707102c2c64b8183be07ac0854b7782620ae25b6c02d009242dc22fc45f00e12d861ef8eec96bb13e45adc5170f4e1eb47428751000e0dc259dd0cf06e12c4e27c8b12964f021c0454b198422042a58ac7cd0c192c4e0168b1190162c3602487490ea61d2c74286c50d5a2f2a585c27d04b9022e018808a960312447e74177841205da076c20901d92bee14d8fc48e1309a438443c78a860f1a3b2c20b0ec92b4e2698ad295e30fec80d470d8aea1c32171c06105c52bb6346904e8c83080c32044b788e612da55fc4d71e952ac61a18ed0951f00c41b84a5d89b63a6a505c33f213d268e1058fbe8947123425149998d2a1f6a280c2690a011de6351835882c7058c3bc498584063ef21b7c35b06dd1ea610d87a88e8f1a743a34417827a105a4a8c4091cf1003e0078bc491a7077c0f5811091a30cbc419c33503220c8a416c01d1e79202e26b87c08fd313bc78b4501810a14c412844ff89fe140434347e18bf20b5a3eec4e304911f4e04b8093050d1e960c984688f3719f433b85df1e791e160f481e103991de611882ec8ecb0a441a58ef70f951d7610880d503f11b8627c82268dab395c72c863b1ca91b4e2eb82ba8d83125c06c81f88d63081c0b84655888a3d247c0464188e63d5231cc2010416081c41b461d840a0824472460b8c1611cc4c483f91309182e55883f9156d172e84b85b88aef160c26745618d3a1f7229cc5550d1a16aa29ac2991f1d14ce04b82608a3319bc33b865c896f05fc25b44fb91a20fe446d44bd840606c225cc20d07f6)))) (q (q (q (ReplayFast.packedGroup 6 0x7c0314c658fc205c4161860c94731aec038496f81160a3c14d829909de0bc426084bf116e31d42c68b89123628ec20580d9021e044c0e2896f18ca28e2650cca9194132d615587e0993b15542f38c9d19f636a45b68e6698eb087c11b867d18e932a62d285a11b0532866bf859b1af932762aa85e71cdd32660ab8c91209a2842648c5f90dae1b7c39187d705ae0aac4ec83271432323e34585e70c19322e243865c98f30e5c1f74c5f8d2a08242534c5d82c20aea62dcc63060626ea1f1c3e3139a0bcc4f44c5185ea0bfc4df4c1f837a02e25e4c03b18b92efe0ab8fb09707130425f8b8280c7018c7d78ebf05051d6e37f875b1da51c5e1138717053d2ef60a282cc975b08ac1854a5d812a06f406049bb90720a5447f47f393520a54436476793be1c0614989ae8bb741542ed834e8b3f0c7c04f8fae8a5b0c7c130408b811627d2153c34f22121d0205dc20713b9022e153808b09c613b427784d10cde19f42d080bb0a5a0d642d181e10426087c2cf870110720a5447f858b0ece0bdc5df89008ecf103c72447018606394471f8e490bce02fc69b836f0e9a1ed42ad8a5d0a621d9a2cfc59f0b4221fc6318a13122625a40a2870105ea2efc4e647019ade317469b80f302ed14b605d808b0b420a9c27184ed09de2eb407389f7043e1c0429687f3060224123f9ce3f0fe63922296cbc10982394471f8e490bce041c2968cdf087e00b46e0853121191c0607385a1060638fc72487010fe734dc018836f0ea61b3485d8b470ecf39145de8dc08e030c0c72885e70b42392433b866f021214b408289df17920a4c6b789bb028a328432e452d8986041c14087dc87c70bdc18089be8177022c153876701760d54120821f049f08dc07dcc5f177502ee184821f04820bc427184ed09de0f8c07d8cf919ca168467684c309a2179c05d8ca906de1d343da8a5d0ab633ac29883df1d32330205dcc5d017632d41618cd481f7241c178830907c6087c2cf84e309da130c1278c1f0fae1f343e786df0e461c7c29682cd0bce1c0407d81fd10a60cac4404701a09205c2296c167028a14b4079886d10a61c043f0452d827a35245fb85e705860adc3f08327139d093e27184c30ada317405d87f30a5a130421f859f0b42138c2768c1f0fae1f343cc86df0e46129c127829510da055c3ed87e102e209c41618dcc849f093c435452d89c61fcc2b6826f0b1614b23f9c0fb02d207f44368d6b10a61c06155832510dd14b61a4859f0b42307c3eb87990dbe1cec253824f0fea1fcc436829f10ea055c3ed871502e20124742802b027e089c06784fd07b1093e60f87d70dbe1f34034806b13921c8c27184ed0982134419e85f902ae1f6c0b887e1043204fc16182ab0e0232741ad83710f3e1d242968dc70d4e093c0408dcd01720c941304c1f8c2217dc2fc89c48ecf087c12082370cfa307c3b389df052631d447f4767983e13b404582370482087c178859f0b4219f44ef8293040e0d3c3a186eb0ece316c4ee89b48ecf131426084bf0cee1a0c33780a718a2163406c8c430cba11bc0e5876712ad307e04585a1183e0bc44ef8207053a277443d4c7598a2316a634c145184b3d3c2534c1f920a0a7441c4c07864e0aea5fbcd491a0a0b0c6954be982e2075c0d74be589f2145a5e5c32b017d24ae10789dc854f0a9c0454767828a06da153c59b13e9022e271808b0ece393c1538a1706062442153c4e30ece393c276867d0cde39bc26284c3098212fc10f82a70b460b041628e371b0604b4026906b05723ae418d892b02c63fc40a780250b1a084405283df022124ae33b866f038e0cd4219865c854f138c2768e6f0cfa19bc72784c3054e351c5e5835903c224ac176823918f233dc0798303107124ae16082c51c6e24ac6c14bcb98c22f0618089de854f19bc5e082a696a3084c05f476789c608dc1208da719ee01245a88bcb01ce1d9a5e5c4e3048233dc2768e6f10fa03cc6a38a170cee19bc5e54b5196a2039c271824119ee08dc6d380490ecf1d9c268827497931a1434181c70b7d2d46271824119ee08dc6d38049043e13b43b384c309a22f245a88d46979339bc153830918ba360c05d82c31c6d02ee15b82b9064a02ea1f1cc630b162f22153ce6f0cee19bc63085e717d1022e337808b054e0f8c2d189e709da19bc50b86770602394c2f38a190cba121c21989671ae2051448843e389da19f43378a1710fa0f8c033803904722f945fb89e706b228440f0891105da0c0c4e58d3901f2411a5fbc87d060234e407c8c6897cb19dc3378bf713ce0c047298bcb8bce2f9450c43e390fa13b450b84c3043e1f741f18c750c122f2a1f1c87d0cde0f8c5fbc359038a244462e8bf712cd0f8e4f3828117250a9e04584ed0cee19bc178824107c60a9c08783f7177607ec10a821113ce0cd4508865d0d3a1d1c2378f7697772eec589c1f102150a9e04583e3097e087c120823709822c4c1aa82a707ee2e0e061811301b21632153c0e706920a9c38c875109de130425f8c07184a2e0a603ce5d101633ba589c0a701160f8c25f84ed043e090411b82f1098a130433b86830cde19f44f38a170d2e2c4c1fb8b270b1a036462181130cba07ec0e2846f069e259c4888743028a1bac0db4b2781ae2e7c08985330632078487b4b1393ce285c34b82f1098a130425f86770d06) (ReplayFast.packedGroup 6 0x25bc42b889b094e2e740a287910f2630940bb87690dce076c0eb815907b206bc01483d29e0f299450b4ed59daa2842781c9fd10f90f4e025908507a601c265acf01051a289c65a8a329e03228c4588cb582ae32d277fc63d0cc61832779c24d0556179c6dd4ed591c60a3452f4ed190ca0a344bb4c91942e272c4b38157192207f4766c14502e13b162f38a1498c7318c761c28f053622423f9c7f31d7f0a3c14d88829d733ae414d829513693ae6446828f10f53ace3ad8cd49d57055c3499047209a1694754c6df0fae2eda752c32b0acd3a86426829712653a6e18282f9150d3a3610886c082eb3b340ba4e7f860a02ea5cec209173906d637381b497fb1db45fe4e7982ae1f82735c8a3052e29ba734ca6f12562a1262ec69d18b9397655d89331572396634a8e489caf055c728c1451c69392610490569c8b1a642534e37841224ba71ac1fd1ede05c26e6c9e5120a082448289e5137e27844f4869907f2415a6e1c76d17fa21f45c9cb9313cd018e27480629b53241447f82931221369e0258da587ce30aa6c1ce8d02c935fe2fc82fd0c212e7634c8b9d094d344625387950f221c9c3b483d91a2227fa6bec13503f135be2d28eaa8fdf1fbc39f4d6b87f2411a6a5c6c300e134ee34a81751d521832696c145050134ae14a88729a2341544e14d0593c20a7443a4cfb8612059267cc299116d335627e90cc98f326fc14e886c863704d418d4c5d941212920e7c7450e8d06de0c9846a836b06d40e781b695db07fc23b898505021e543c980f30db61b9c812488f83ae06c22cfc7df0c790a0e23b89851eb22bb2140c477130a3bcc0db408b9e82017c14140638116018c140888f0b3d2d767978fe706d5223e337835903c607842d1867d09de138c11c82ed111e2c2c1d28b51098212fc6778cfb16ba163412f80a318f12d76268826f119603e469b8d3116ba342a585cbbb05360faa447c66f111d167e0458b0b00c60a0403f84e3047200e43b6859f18ba0bcc1d28d0498bb1314261867d0f1e0bb466a8c5d05d10bce67c82f29a0b1db42c58cef049e33ee69a826b1c9533e614c829b19760bdc44b4b0b81162c2c1404cf7995232ee14c829b11812c2e03f8b0a993b072c19a4b0b84721db401a8c9d006a2e1414148db8d2e33aa140c063011619bc14088db06b2168c0f087dd16162d4465d83eb0456247c1818a6594ca0a344744cbb85360a3c5dd822b11220c0c41d4bbb97760c0c17b883c9777229417a884e9617130425f86850cfa09f467c8b0a9237166c69b48db91b61f7426084bf0d0a19f465d8bbb03c208441968cf712362d4467cc319222a097a67bc22b04fa24945a842f399ee0a5c17988a299ef2aec17b8a6e96a32d4469c82651b8532ee637876c971334ec1358e5296a309ac1338d1091b7043c3b687dd0b1613bc27188da8503018c3378281111f0d642d18b508a4f21540a2883a87d70fac18182f712510fae54382f512a50a06031808b0a4e1f7426184c1097e13b401e83eb05021634205876d911e0a6414d828f110d0fae27787dd075219bc27680a7098212fc33b8b8919ee163448d888f07d6044c65d82110eda0cd267bc58b1e81246e67b8299051e246a67bccf705160c045324cf792660c0c55d4b8985320a3c67789250456246e5c48303123533be73f8e4b0b363922676c03b14b92ade4c483b7156d33ae1038faa99cb2aac1458a4899bf299c14688ea8317062c4744c1f812a307a031c24100c5335e04c80bc995323a414b8aba993b036c05e4c7585320a3c51b4c438aaa2aba5c1c477141d2ace0ce832294af3bfc03b4a3d81fa232a47ec71f0e49236e7a083a88f0713e485b86f98df2145a2edc697040e176a127c8cb01f70a5c55983fb1571018e03184c1097e03ec205858d18ea0d5476b803d049d03ee0318b8300c6043c01e80a7011603ec27682f1098a130425f86770d0619bc63a858d197603640898c4304221db6654865c80c703ec03183f705e21db447188e9125622fc1848c9c8edb022c07d806307ee0bc4207858b111e0c2451e46b58bce23f4253406381f6022c3b6835509de138c1d4837705e208dc18480630b16247c35a88e311d2236c45181590bee41bc22381450f06219439683250fc20aac45846b5851a28f45328a5f144e295c07e81570bf21ad48264063898212fc031858c8edb13bc27183a909da223c2c5837705e215b435788e3117e23a43a3869d141e1d0423787d10a3223ac2f3904b11b51abe14b8ab915662aec10680cb07f61a541ec876d094d167e0f5859f0505062e7528b068237179c34580cb0926081430687d70f9a1b7c39d81dd20fa1e7c0b8817507ae046c0478619028a051c034818b0d5d064e0ce81930665247e426828d123d0c6e18d82ba99ab33540f8901e99ab1a14341867d03f240741774cc192de25f25c1c355170532ee55c828b14bd32a62378a0f157626241db8481156d327642688a312df08244b74a3d851a2994513891f193a297a447ca3d117e0a2c4474c9d841a25be2fc81570d2a32ea07dc2f1011608dc10f896f06aa0c2407d828f0536138c27684ef0cee19bc65488911076220c4468693193a055c10488930656197442a846f028a4472654c58b081e32a265dc4a70f2a319636d87270fa23192654c4e309de12fc1d480638b161a14341838900be)) (q (ReplayFast.packedGroup 6 0xd64109871718b61e3e1048b9d028a21dc0ac8c248b0f0bf44b7458387f20ffc2c188748aef161c2bb471985660baa38bc957052a214a2c1c5870b061fda05dc581017627d238ac2ff0361184e20f87a48363081c0d845898fa2184c2f0904a896b019c75643d582ae082417a8c68836305141ea40bb8176243c03181b10176279434d84b50b12280a2efc22b05de2e7c15985328b13284c4f28305040e01fc19c858b0b12161481288170b0215b433e8565053e27242ef85d120f210c41858a151eee045483690d51c99177e3098ef2853f035c1158f170442042c00c81e11f5e0acc17741cf8bc2177a05dc0bb0362073c2c583f91211073e4ef8913178224aa05dc6990362162c38b8c51017616941fc89e113fe270c5db81cf0fb102ee38b81b118a20a7c1048e450f2a1f4438b81b118a2162c13780bb18a225bc63c429f925627a205dc0e701761a6414f89bf1b9a1c547558bb71d0a42da38bc22b0362018c38c8ff10f1e09fc38b807f12b91c5e6308bc10e2d1c6611581b10b0a018c33e82f10e2e01fc38c83f7164e043a38cc2f10d321c6403f80d70422257678b810a8e33082438c8159184a0514495895c8e3324ac4f147178b16018c6308d0507f224ac1048e450f2a1f4434c89e302b2126c8258c25082217842f3813d028a27ac4ae84870442010421e45dd9e2e043a22ec3670bba133a0e8c87f12de21b20d8c9f30b163dac7fe866f069209bc2b6848d0d3206c4503891313fe27340ac8209067a17f425387950f221dfc393879f088a111c208837b06f2074443f87170b460bc483241d1891a19dc2b680cb15e21adc1d5845d02f211b450641b18d32162c7b58ffd0cde0d242c2858904de018c2b681b101ce168c14f82f10e2a1c6474286c3137a2424480904f121607442f085e70c2624543ca832b1c8a080c47749bd841241247d88c25005601c4022804b009234420d8c6990b163dac7fe81b1091a19dc2b68909120220e4485833d02be17e410680cb094e2bc43ca879107561dfc3cf86b7088a11740bc841108b311b448641b18d32162c7b58ffd0cde082425387950fa226f41ac81df0426411c10484a70f261b9c33b856d13862714436895909362bc420883ab08da271c2258459028a06c24decffd05e225bc34c8209094e1e543e889c50bee18442cd89bc9ffb0c247fe905b84561e3a7b5c3f720b627ec1fe8f6b10f5416e1fb83f907fe3dac43a504785fa3f9672490471fca2eda827c809099d409640b84ce8c2717f40af86770cfa1dfc39386129eff0e447bf4f818efa429a330c2091f421e543bf86db0bee0564223904102e20dec01580708c2711147c084110552177a307c6130cc2183a80fc46503360f123fbc7f7099d40762fb8610a03721fc14889b8915322a443d473b81ca07e216cc28d051622da0e8c6950bf218343eb87cd0f321cec39184a703a607441ec8cd505b1404e14b8a36a0231a542f3849f0c7f1e543c987d10f721834331863e9f1f3e3c43950018136097a7fbc14512d225bc4ac4fef95d225bc53f4eff94c629a44b78a2a8e67056467546ef8e661bba189c61b06251fbe77583a88c87179c77f45238d1640f42f387ee80c7190c03184e9081a148c2dc4fe389de13b47334ef38e820d3a321cef30c86018c2c088731fa322dc14588889f9f0bfc05d4ef38c86018c2c08ef31edf0a5c1468a369de7190c031858116a112162428f9496a3277c14889ae9363278414889b0920b23fc14889049153279414889b48c87018c29284c309823dbc5a883f70b721534272855f119a21cc2c0866f0c860c94109825d06b20c2415b8889119e22a477988988c872324421885d119e179c3214b519ede2d444664fc583fa05147ddd09b0c192d467b788431ede19bc5a8821306b20c247e24b5186063eec7b780630b021304337867d017e3f14184835903c20bac5a88fc9863209725a8c4e916a13f16464830312de22627ddcf6f10e53eae19388809edf3dbc14680630afe16047dd8faa9f7f17e424783d29f77291c1fd8a409f573dbc14680630b0224747d58f6f051a3eea7dec0ab12e13eee0318581148d3ece51282ab14613eae7b780631f560a342c08a4a9f573dbc14680630b023ecc1468faa9f671604337821306b20bc4184896f143d3eae14089709f431a542534f6f80c615fc7b789f31f1f0fec4f642d38e460b4a7bbc3031f413dbe4838f6f067e018c3378f7704260d6417883091f1e284c337821306b20bc419583250afe15b47d0ca150d1627ec4eb89c909263e5e30d82ab02ae404a7c7cf7d13ed0b4e39882d304e20c4a7bec96f13813dde4af89f313ee0a061818695173905be0a28205050203cc0b74f6f80c616044d7416f828a261423b87950f261b6c373816f03ae12f27b4c42508d9190e0fe868b08ee3f8c3214f578d2a179c7ab4f658dee1aea7acc15f08893d5e23b905b13090a0e2f382829e9f232c1468a4883170cac0c54f49934a05140758aed1e5b2a841938b06958f0fec56348958d2a25bc5ce897c8b3f15b4192832b115e239c30d907d0bce167a0edc2090d3215b44b781db094e0c941958793112a229c3dc8f2c937b08244b784a710da1e4c3dc8b9d12b20c9419589bd139e3cb62f3861b0c792e7610484a70f261b9c0a28c2502ee075c07981ae87a70cf482e41db8d32) (ReplayFast.packedGroup 6 0x129c24f81d3040611bc1eb88370756114419581b71091076e34c829b0b02162c0ed85a507f213ec44d8159176e271c3e6885f0e460c943f082ab1155076e10486990536162c7d0896f0f2a22743e885f70c22166c0ed46618b0202ec7fe8cf712b23ff417885810b1602ec2b683791d420dee2c080bb0b160dec2f4c8bf049e24aa1bdc2090d2a16042c580bb00c60a5c07d8fa105021e544c487d1156a412c5cb87170ecd0de634a85c105320a6c42087ff1172200410483f91f421e543c8877f0fa21da445d85f702b2126c330844720964104612811f0d760de41bd85e900561ddc06786f70d4e10741d983d692b3018c795801d803a08824abc063044124367d085f7223d240e155890292171d043a34909841a0fec253490584e226ba47fcb5110e523be26484cb0b191fce0a281fd069e1d043a186db0dd61fca454c1570bf23eea05dc9f7017627ca0e8c4811dcd02ee0e880bb1782277c49583f700c6197a429c46f0c250b4e20682d283a3241c0e889f690331a3c0a28956901307c408941d193e602ec03181d107ee197e03f85dc85a715a47cd41d18176074433785a305e23df20fdc1f10221064e0c98ee683a319bc2c180bb85a602ec0e888a90fee20240fd865e902f0c1481e85e721510b561048fa11e760b520fdc0bb03a21fdc05d81fb1011073e20881ce9013241441c47f7a03627a232fc87d0cbe21c23c7c5e70965197e2bf8f8f1cfd11662c48eb283f702ec45482d3172615fc4d883fb1cfe277a0e8c2d30176018c337867d03a226e450b881910fe244c50980c90afe3cf410689ff07f611641ac81e1042625a432f89cd12260bd40fd465f93fe0cfc17582a90566276c0be8a0702b203b4505865f0e6e0c5222cca130ada0bc418489cd03f60cac1928a1b13b61a3c4e241fb922627340ab8a1305a6285c2bf89ff07f612347fb896901d6276c1938aed143507460e8887b121e11643378359042625940f082d3142215fc4fd8493040a0c0c0a2878f1392055c2fc81fa8f1f0b4c508857f13f6124c03188171e7a19f417582b313ae03ac0ac8a0288b302ec4da833f05a628442bf890f0ada0c2422c832b064a3dda22cc309139217e4487815705e20b4c508857f13f6124c1028965028a07ee07589d7064e2854762868b1f7507460e881fa85ab1a547f241fb8cde0d640f081df03f61a5416980630cee15b433e878f122220e4404857b0afe15f479e890907f62bc425382d507561e4417b873112020bac154845d056611b44818edf12190b5616989110afe24241fd80bb11fe03242be857b0cde0d6410988ef03c2077c0fd8695091a018c33b856d0cfa2bc4253890b07561e4448a8327120605f416a890105d63fd422e861f08b11e3e33783590426077c34a82d300c60c0c4fa857b0afa256442987f7028a1e3c43c495985a619bc1ac81fb03be084c4fa857d0afe15ec18181e10d2a018c33b856d0cfa242c4b389d5064e25844ad83fb15e23e844b783ab0f22256439882eb0552117476f846d12c5259e4b58a0107f62e72485c6950cee15b431987df12c20fec5789011075611bc0db90508f1f11bc239878e83a30744192832b05e21a542b68967122a240c184861b120240544854967864a0cac1788695091a02ec2b689b30bce0c244de89670afe270c435886d10de0cfc7cb49c3841203f41fd89c302ae17e469d496785a621f44e580fd1931074648382f105a607444b388530afe0c244b087ed12b10746178869505a60c24648857f13aa3e3c0e849d59f1e2e724d9c2f105a6220450c83090afe273c50087ed87f625ba3efc68b0fbd0b4e169890685ab0aac3ca87910e4e1cc416a827106211f7e10187da8ecf19dc337848708ab17b432e42d38ece27dc22a80bb0b1e1fb4337832506561a4c2d182f10b0626cc4da8a151d8a275c08a89c90c360aac0ab863d05a61f7a4e3c20902ae1a4c4b781450b4a3aa40b849c58c36405450349b38d2619bc22a82150656168c17889bd00fe26ca4dec209094e25bc3ca89cf0fa226ee2f384b3138926ce1fb83f9022603644f6495788ee21e23f6c66f08aa08542d182f112ae02ec3f689b512ca27240fe8157028a26cc19389d702fa0aac3f0872b0dd61b7c50581af02da27ec0538067178926ce4ab866f08aa168c3f68965028a27242fc815703fa1a4c1788ec51f7500ee01d814e8fdb19bc22a82150b460bc44de89bb0cde115419382090d26168c17881451366178485089d502fa1fb44e049b38cde11542d182f10d26051443c846f0b1e018c33b89b28fdb1a4c75583d51cae019c3f649bb937a1a4c4dd89cf1d560f5403383f707f2044c06c8a00937b2564755896f00ce0fdc1fc811301b225824ddc2090d261f6a4d9c7170cb9255e4ab876692bb151421f476781761d9a4abc455111f19bc2c1487983fa3d543ca87930db61b9c3f9c88f02e11f6e23b85e70c7f18fc7aa47178a7615922c1c3090b45115605d89bb0ada318c3498eb90b06123410489570bee056438b87f3067a0bf42c385890f4216941ff87950fb62edc4358f550fae09cc23781dd02f211543c7cee710f11c5e05d866f0b1e2ff44dd895702b2318c2fb8eb904121a4c184835904261c5c62d81450f1e35bc0b8495793660a5443b45838176318c349866f0b1e2ff44dd80631d72160c2c387f30612))) (q (q (ReplayFast.packedGroup 6 0x179c4b780fd1a7513ee2bf86771036288479e83fb06f640442388a22899b25b43f68972896f297c4bb8a67144e12341048695064a0cf42fc8a330c36116618787a087ab0b541ea8a4708b21f7c44944598afe1f7c1dbca5507f63bfa16ac66f08b20edc16a80630cde19f44068f3d06120d640f08719066511661ea81a100c619bc33e830906b2078419982eb05660f66416822087ab297c3ef8a66876f25dc16ac21306120d620edc2671a2503be05d80eb18ea03bc07581db01760a3c33785a306560bc419382d512f228d42c183b714510b5607780eb03b619bc2c185a305e20cac10a80bb051e0b544ba896d1d5625bc03383f707f2044c06c897285ab19bc2c183270b460bc405d828f05aa271c50f42d5944a3ecc16a40ef81d602ec14780ef14950a7e2a2825c81df03ac05d8c750cde076c2d182f10d2602ec14780ef14c6160c51285f902ae179c30687cd0e460b5c7d983251f8a25d2077c66f03b608542d182f101760a3c52682090d2603bc7d083f707f201fc08980d91481076e05d81cf85360a3c44440eb81d60a7a0c5cab9052e238a075c0bb01d6062c14c8aa8831703ac49e81cf0316076c05d829b039e03ac47243b785560b560a2815703fa05c436c82c78e3e0b1a0e7c1cf053f03ac2c08ade849f107c83641cf83b602ec7fe829b01d6162c0e7832b0d26235445088e7092617e42aa859e839f160405d8ffd161603ac34980bb0536228443181fd028a055c2fc817111521b5c2f3872311ce0b5c19382ab115d05de17e830514dd03ee01e8e9c81d7073c0758581127d03ae0e780eb01ae25642c085850b1619dc33e80fb049e2aec03f81771d360a7c089810f03be084405389a50e8e1d0c37584b715fe107c776846c853f1a74504820907ee129a0bbc07f041205dc1fb82ff13b9093e075807f01f6073c075895900c6093c1fb85dc849f160412783eb06160b54734424f8cfa0a7a07dc0fb039e062e2c08ae481f703ac03f80eb12b2073c0c583270d2a16140618ed707ee14cc5cf82231c923ff407d418b80fe1a5433785a305e2085406b85810d0a1a0c0618ed707ee029c7fe83b7198202d40de906303f2088c11681651c9204c40c58a82839f02ec14c824f039e2ab21dbc2091a5a3fba0e7c0bb0532073c497824f81d6076e031807f1e2e3b5a0e7c1cf0d3202ec14c80eb01ae25642c0858b0412076c12783f70b4a0fe4536807f05fa2edc08987d703be08443cc8f5508de3b9c305424f83b6073c49280bb0532073c0ed824e86f7120c309424f86160b5453540ef8f261ee43ca87d101dd03ee337832b04123e843c986e70b460bc407d41db81d6073c33785a300fe030c06b82151dae0fdc178869912b21334342868303b602d40de80b720c607e4111822d1c920094098818b14e9076e06183f70cde168c17882091f421e4c373869912de03ee07d897a839f03ac4ac80630cfa01fc14f418b84123e843ca87d10cee19f424d81cf209505de06b8113021e07842ef40fb84120514612817703ae019c0d780a71dad03be2aa864281d716042c580bb0cde03bc07d818b195223641ac8ffd0426269447480ab12a62a1c0ab820d1952123458581451a5a03ac796418b81f603bc2c0858b017619dc337856d0d2a062c0ed884d1252251414b85f912660d640ef821311f202ac4848af1076e1e541d5894b0efe11b42088f59128d076e0c580fb01de16042c580bb03b639ac17e824f05a90de617e82090d2a0c3c48541db8412062c34a80fb01de25642c080bb0cde0d6410981db10ca0a0e45182fd028a13ec45441db8cde0d6410981df04121a542c0858b0cee2c2c14182d507f603e44cd83b70fb62bbc0ed8af685072a041fd83d8831703ec4ac85810176062c42682971ffa24ca0c5cffd06060dea07dc9590b02162c05d8677053603ec65d88d91ffa0f5207dc0bb05360a6407789590b1619dc337856d01f6062c420883d108a0d641fc81df042620dc2fc8699091a0a0c4288327107e0f4c42481db883e1204234418b81f602ec14d829901de162c0c588b9112e0fe40e9c2fd05a9062e07d80bb0b022c2c07d81db017503ee05d829b053203ec7fe884081f702ec4ac858b0ada3ff4181837881df12342c0858b01760bc433081d301de32a446c88e9150e254c0ab8f490692062a077c1d30cc20bc44ac85810b1602ec0778e6b0bd21a542c0858b04de15b414b820d01f639747d0879508b21aba077c1d30b0203bc46544fb9146055c2f388eb06560c9c4328f01028a2f0a187c1570bf23192077c1d30cc20bc44ac85810b1603bc49489450d2a24243ca8589128d03be106869505e212342c0858b0ada13ec1fd80fd01de2a0419e85f902ae34ec82685e70dae2bdc391879f0d6e0c9c16b830f153913ee178858112de0f661068fa10f2a1f4444a832b1512179c2598a8283a719844ac85810b1602ec33b829b03a632ec46c83d5909e2294104869907aa129c433879306560c943dc88ed1166155481d907b10a6237a0e9c69901760a6c14c866105e225642c5826f0ada074c42088970ffe22e4400820902ae35ac1fc8fa120ae309402487950f2200ac39385890ed201c43f08eb307b21aec08e80ce83a71a6405d829b0cc20bc44ac858b03b621141fc883d0bf20cf42c5884505e2123433b856d108e16243b587950f42) (ReplayFast.packedGroup 6 0x82c18087c716ca412a3c0c20703fa216a3b5c7cd191d1b8e1068fa08db31b8c14e86d88ecf0e942dc41b5836a1e4a39fc69512191876072861c8e3f425401d46e38dc629ba38cc5f905f60a9a385c3ff15551b5e44b86d711451b96372909d060a0bf444b46e5a06e2302371c29514391b661488a268daf0a4c44146af83fa05145f4466184020a9a321c6430d5e0a7433046438c86238a357cab90522297a330c2951475190e4468293117918fe2d289988c6b11940cf44558cee19bc22a461d8d0a1a0c0988d7c8c271684736434f8d2e0d3a305c473154d140e1d48503071111b6210846c8bd31a5434b8ab88bbf17dc7c09060854f1a5c15345dd86061f7a2cfc5f70bf22a0a27dc20f09f5162655c85db150913ee101820911e1133601182ba896f1a6443c445d83c22c4a22cc6970fe50fae38f873e87ab078440443d3926207f44c341b182b206c21dbcaab15520fe4551437b8bde14621b3c4db04e90d962a183c48623174c78c42d9812a024c0fc426d802e0064072415f8a8a097a077c09f03f103ae0af8366817702ec07780eb04da2474147893e84e710347cd419383be3f82077c26d017609cc14580ef155609b4077819315c90a062bd856884db0fac136427381de03ac52482d9032603ac525827301d6291c51b8305040e0a0424686970672018c2b6881d12e23cf424383d506520d3c517873d0c3e1e7c2fb8a42850328dc5238697060a07f41a787430f32018c33b8a0f0c8211bc1b241fb83c207ea139c57b076e09b613680bb04e60a34421427381d62474136c27301d60a040c980bb04da03ac139828103260b660758a4a85030c4405d876d0502018c33b82d90ff2221c4498f3d111a0c145c18a0f10aa11c41bd888a85b3404c05d427381d602ec13982d920260b64075888885b302ec13982d886230b6405d42d389ae09d2140c28111220a5c51f4281851a0a2c460427381de03ac05d832b03263c1c2bf861d04e625e44488a53015605148078493064e28d419d817d035e1b9435b815914b109ce0c980bb04db0a34466424f828a07f434585e71151064e0c983eb049d064e127857f032602ec140828d01d609b446a849301a20cac05d828d10c607f419f8303028a0c9c14f88af049a05f413983091142055c15581dd0e6e0c42139c0631f86354a136c24f03260cac05d8281051a09cc42e8303051a09b444c42b3828a215a139c57d0af60cac05d828d00c619bc33e830906b2077c0f082eb08ba217418186950cee051443c846f08e611a4463424f83260cac05d8281051a03bc075866f049e168c178832704e6268454f8583049a05f454282ab1cf2417c188428381b201fc61c42738d2a082424683270cde168c178832b0ada223c53d85f9061e1cd43ca8f5508de09b44c0824d05560f4c73c8311133e1cac0bc87811d3e1044830899c84db082434a830f0f2a3d54237870b02ae17e4246833f028a0b4c0b885e10dae1464391854d20aa09c413986e3034e09b2127ced50d2a0cac43281fd0cde19f4181814510f211bc239828311ba0c241ac81df03c20c9c74f813905d5064e127828103260acc1f5c06300fe10342ee42d3828a18343e7871f05990ace05d828d1191093e0c980ef15bd064e0c9828101de03ac031824f0af615fc2be82d305650b562f386950c7d0ace34a848d01760a3403186770cde15b415982d505e20c241f58869100e22d445384cf0bf20f4c1bd88e087d71a54104848d051a0cfc2f383eb0c7e1a54104848d08de11c425b85f9061e1e8430d87fd08b222b225bc7fb113e116630984ce87d7216442b861b0bf2116216ac35904260cca159c69504121234146833f0ada0c9443487f110be133c18180d10566215c2fc8157061e1e543d086e31eaa18640bc846f1dce2182127c695091a02ec19f866f0ada093c2d182f105aa0c942c18ae70ada29ec34a8209091a17e418787a10c362a5a16ac5a305e21a54104848d067e269c2f3858312fa33042fc8157061e0fdc3068d3b0e161e543d087cd00ce3d5431a8723021e4154053827104d9093e05d828d067e19bc2b6886511d60c0c109832506b222c4184861b196a2ec44514193850203bc0318193049e0b521b3c47302fe1faa127c1a10cde0ccc2d182f10d2a08240a287db10f211bc23983671e7a093c56e436786ce41b441a42d58cde168c178869504121f6c573419381760a3407782d5060602ec146806303250ace337867d06120acc1ac81e105d5064e34a8209028a1f6c43c880708de11cc79e819311c10b5634a820911d60c0c3ed428181d6291c16a832b01d625c4181828101d6018c25b428181d603bc16a828104120fac513814502ae05c436b8723064e1f841558a328503018c33782810b460bc452484b78d2a19dc0a2887908de11cc1b2c3d51e7a0d9c1b28465103d0f562bf857b0cee2914773841f203d0a0652483030afa15fc2bd80630cde19f4184835903be0784175845d0d2a051443c846f08e63a7c4458a4f07f60a0216ac0eb01de0b54524857b076f018c16942d5860603bc07580630cee15b416a83d5096e15fc1db882114c625d45288a251e7a1a2c19284930bf20dec51883d314b50ede2bf84cd076e224a266c695041219dc26687f910aa220c79e830f064a0dec39a88852032222a266c57f099a13ec0ab85f90412)) (q (ReplayFast.packedGroup 6 0xffc87248058d32116c1ff8afa90070c0417f89408f67081c7ef46e59b0607e2355cfeb015d190e26d84d709ba39ba2e3cf3d0b6d16763558226855f0d141a382ab1351091e03a8c5317e6091c135826717f22da2123c247055e309a259c9cb05f22442157c34506820f8a123c2470b3a2fcc2e3829306860d1c259825d09960d1412d8023057a305403a8c5317662da41358f33188e0d7c295805904321a143398c4f0b6e13e45d584d31396276415787b2848f0d0c5f9807518a612cc5d98b690b3a171c148834704ba132c1a2825b00460af460a826b03ea0794123810b10de0aac43645c786822fcc03a8c5309662ecc5b4826b068a26fc1a189d1068e0974265825b00460af42e3459d97e601d462984b317662da41358347135d12ce03a8c5317e62f5c2598267068a0d1c4d48343135616742e3c2ab1829167633d83430ce60d0463f832f19160cb203ac34303ca07b41a090dd065e0cb484b8074896701641388bd687a3081c105884a875f1d043e8877f0db60c1410788950d2a41cc0ac901d0966413426a804b11410e86298855a811f0ebc5a483a1000a023c1fb868303ee19c40f38497180216f42d28239048201fc14483590eda3c0c32143af8742004c01585c700ce2514002804f011e0fdc34181f70ce2079c24a8497180216f408985a501fa235c401880500e2237435d86c50d4e1ebc1d78ad312a631c21d0cc0103ee023c1fb83a103ce04445b980f903e619c433f823b04860f421d0c3a1212e324a1d0c08f18020e8462683a7169203f42e383668743023c1fb81f703e619c40f3867f07423004089823b04862d2407e83d1986a0bb41ac86e4811f32042ce8c81073231341d1800509ae004c01983710e9225141ad85c7011e31c488983d117c22dcc4b0c21b010a1a9a047c5c719020e6462683a3000a135c009803306e21d2c35687491d0a2514027835b162e122c4b080f7043241c411386a704ea145c0b381690192021c04782951e4925861cc83a30026105c64a82c3183643fc21e495b8b62159a4acc0f310d1254e86d8c9292973fb43e045c7892e012402585c6928b047c08e8c1b21fe3222486c11f0ed7170c20e41d785ee0aac2fc861b03ae1daa485c6a30b6d075e391873103ad225622d8ee3112923f60f083588337066c47e48e3806a238a2e8c6570ad1093e181824e877b18a426783bd08d5173e2e785d10f4923f60cb802491f706747d346298c5218b426748f98afe3a5a1f9c0d907e523de01e80b891d714f429f846491d3131c2b247618ee61d82248c4930922123457548e78922123456748e381320092129c6a9210906066e3808d04a6060435348e18a5e0eea46fc02900e11d5627c80490e922cdc7429032808301043aa48d99c8a3f5c22345098436142246ac20f18b9230614f8b3f1d2d0a0e10a82829177028c85e48b980c629c245ac01b214522ce7398234915f0c8481645d98bae0ada2eac5d90baa1a1a456c0db050d22ae29e8568915307f40ff8842914f101c3bac7750e9917362e785cd0d0d06ce0ff80ab0365229631383228eb3052c0a680de86a3082c14b83508b9303447af45958d3a083c1a987410fa217dc30887430f32129c0ac88a5060a17dc34e820f091a0ce41fc85a50b2a03341a987410e7a1b6c3bf879f0d6241cc83085c9089a047c0258758914b0c1434e820f208241342d28fde91431d043a1877f0f3241cc4848c2b1d1e1dba44fc5291f71226e1058f850201225614e882088b71a6422d448f8d2a0c045bc84b288b708341ff84a6888b0c1477040778af20cfc24787410e861cf43bf8a0b0f3e116c22240758cb60732000c077000201d23c4ceb10f1211f2448c5792029223e6f48ded0c7637ba446c20b0ff5222e4748297142d221e4f48cbb1575220e29e856290f319dc33585b6903f19dc335851f0b6d1496107881e8a3f147c2928ef081ef03dc00248698096166c2698da490cb047c08e8e2c90c71a643478abc80db00ac03642e382620b8a18bc20f062d1f8e14787e28f0308143c045e98d2617a2430c2fd1cf1217e2748fe290b715e47d444858c4a121242cc54316c10d8e24788fa80130d8c004485786ba2d2a1bfc37f06e1005600a8ada90ab0e9c2dc485393da27cc1fc89f490a3150c1e047898f121d32427c40d021d212622e82ec8f8b035c08545a98b522082284c5370a121ea2250c699094116a63e285a88b573e1c3e285aa908f024453b4845803642b204ac095018120fe13e815e906b1f040168a56905b012c0248d90900f14c413480851f9a02c21e9c80707a513ee17e88a887a713ec1e947fb8d2e1fec1a944bd82fe11cc25e48218d360d4a2d5c69b0b55207e7c58ee089571a647b344a18956128240ec20f0d3a3e322d4c69b0b51206e34d85a90f8a3e1a406ca95049a291a404c46b0845110e2fb8442900f13ec103820111ed11b60cb846c90032bcc57247f98ff21f1a35ac6950d691ce62f3872d8d2a2e8425943df8a860f7c1e04669867617e417b82ab0cd21cb439c81d78fc2075c18a47ff8902197222cc30308b11ff60148d4a8ff72d9430747f996ca323a30ec2b5004618723f9cd3501e6337208dc3030bee056408d47f187f624da3f6c05304511fae3458ec88db323f473c46d78db21b5a30ec2b5004218723edc0cb019229423d0c5e70d16) (q (ReplayFast.packedGroup 6 0x164c5b4898281db11bc341867903ee19c40f381ef092a03b40e68b4b08a20df45b0815d12be264c2b9869903aa19742a688f3041212ac55c829b051e260c1ac885d12e2042c11e897683ab12544c78419091617844ca85f71432260c2c98a710e5a412c22681d5193d164e33881e7144511d610483030e5905761be849502ba11cc5c9437d88de07bc0f380ed039a11440ae8495092e2b5c4c881ad06fa436432b8b6f16fe112c5b890ff05862d8a1bec15d08de07bc0f380ed039a26440d68b4b15be15cc22886790ce219745bd8ae10d2611d41be800488eb2b3c57085f70bc22c2424a8ad70916143c2148ebb089a2dc2228c495030b06145718ad708ea26420c2c829132e11c44c7415d802611bc0f781e701da07345a5849502ba03b45ab801313e6043426f85650a82164a086c10d174503b623786790ce2425c5c180ec82bb2d845a440eda12e03b45d18013092a125c78e811516ca155456583f9169103b684b846f01da43fc0c2815d022a43c45cb415d88de425c07681850852125478e8b6516e62b7424b8acb07f215cc41489970d3243fc338848b1e2e130c2718423000a22d45cb815d0b36114440e8aaf064a160c54d8a7f0cd22ba25cbcc230586328a5b9d0ff0aaa308c161842919452da614c881c905311cc23b8adc830b19e433884290cb903b684b8495092e3bec23786790ce203b463b8b8302bb125424b8efb022a3c745b2855515960fe46368b6917f503b684b8b73023e125424b835f08962b3456c8ad7158627c4414869907f22e5c56e84770aaa263c58d8c85081e041c0738b4f181624ec0ae802b053201c455386bb064a033c3538a93030a03b25cbc49515ae2b3423786790ce219742f08adb14322a9c195898f1727051449d4b7388de19e43388c8d16e62e0e878865c96f33bbc4f94b73892a125c08a8f1d16ca155456583f918fa2ffc5b4c59b074600125b2c9f108e227e25b0c3f9132611cc56c4b518996130c2b24b4b892a125c5618ac508e6262a5a4c3a317352cfe2738564966f0124593c04b00b52c5e00b909888c7312c87f8c16883310644c6446188c2118a589c9f7155a0a645724b0186821a8c2ea4aff89de3f0a220c12d0881106e08f841a8d9f02ac3674af78afe10247d24af38d8e423a577d0b115db0b3c18540ff841a03fa575c79908b52af60ab81590a352ae614c85aa956b063c0e6475b8146152c12f451d81c2009220ec11f0839146e3ad87ec89531474254851a937b3a5466a47f986021fe200ec01d13792a7e00e900c91c7007447143bd803a0ef2314c01d0c51171e00e85c6833700740cd481f803a207a3acc01d0eb1063e00e818e8a3f007428f4577803a15da3cdc01d0f352a7600e9078950b00748354a83803a3d0a3f2c01d0fc9299600e8ef092d700747404079803a01e2012c01d0049133e00e84ce915b3b0c53248519d3225ac42888ac8f1306b43c4436d80620db244ac6770b791ffe31287fe8563083c44a41b18d2e06c20cac19505612a062c0896690c7137454743d1841e0f422c4c69d10c5037e00e80de82ef05dc2c449c78606271a187c2f7061d205e17a8e5683630c140d8466186021982348c691102d29de19e8b0094e31a5482947eb83fa1faa2edc2f90bb5022e7b0808a94db036474b4a678f7e408252fc68f094d23f6452832c86a31a441a842e785d20b9c33688fc8c7b1a342aa863c94b71a5c44d49a193422e7a158c2b1064520064008ae094b312bc28a4a578b5e16cc2e64a5580663c4a529c3ff10e507fe101820103fe22f2527c639069528fe26e837094771a6451045258d3a149251ac2910b9128be3478f54940f00b45034a298bf20bec3064a2385e20d62510c20918491bd626b8abf09ee1bd250ec4870879286610783010e59190634a864091b70c1446d4a0d9e9a128a505c6a10b452016106880491a72e041d288d28f4715b41f644a58d320fe42b987a30f321292284c2710a11094e12987489413136c3e0455989b609a42ac8eb50f81281e5d380728fdb13f43f64a0180fe0ea24f5c1e313d527f610482d493f70c0c83749eb84c20a1a262c57309550076262801c93c3071c21e4101841a04044eec56b0f2e116a4ecc57f07d9193e0718e868c8f193c32386868eeb1dd420249d793ae075c4e449d588ee080c7ad45498a920c84131446388c610f24e8c53b0a7a1a1a4e2c15705fa413239dc2d90e75270e2c08980937b3cac2678541050d26d629d85411f0526ce43e89fd142126c62608c72915f22bc1ab8686934f078c143488b96062a1458281d7153d221e443888b197630b24d0d00b1d311b861b584f9219d094613382710a621b840058250933f0e2426383c892f315044bc499d83e20a224cdc0d901a60f124ccc0311313135c27c8b3a930f16e405d856913031a7c2de497d89b60daa3e9c7d3018125e6090825d01360a220bac15902ea41ca4bbc0d7051112961018473094925d62a0853292e71a7c7a341ab8356202a1f9c40b07e525be7138d2504d236e24b6c02912b125ae45d8f61078525a6138859c92cf08ac144496582ae429443048c184b60374460496384e242da4a9c3f71f4925162eb82bc832f065c210846691bb0cf40ab86ec91af24f4450d10d126d03ae34a80ea90df1a8c2d140ef84b6026c077486d852a15d4425c69908b6) (ReplayFast.packedGroup 6 0x304c86f8c33089a31042e18361092e001402784d50026105c78b8b67085a2f5410d844b187e436461780410a6e30a437b8749151d112e07b844d1882013c24a80ed1826437c61985c306c2004404783370e920dbc2178c28885b19c40f3831906b20cba20bc0f7092a03b460990df18661134620804118520044047865b187e004c002804f0b860d8478b8b6706de1d2419b8bd50632088400c801b04c2132c15d4013889a03dc62080ed1826105c008808f0cb630fc31984c1000a125486f8c33002613bc614842d023e135402785c306c22c3c2458495092e0f04617852f1d621d243a687770dee1ed43b58827101e20bc415855708ae1814252442d8022121c04744178982004404784e909de105c0e580f716ce30a461f844d1882001426a804f092a03b460990df1866170c1b08497078230bc547852f0ea21bcc41885e7105d105e24a80110912023a076c0ed082e03dc161844d1881105e12080ed0022023c2188243000a0b0c1548b53046e2f3460884171e2e2dfc216804118b110b6079804905a5105e02784d109d213bc5cb8c590b36145c3d68751141103b607b80ed1722104e121801285db005c80141f3802210b404740f781ee08ec0f381f305e219c41ac867f05da249207bc005082e004c162845101ee003c0208c59157e1d4c362823905e2104c2258b5288a319fc178867103e6088c17681e706b2249201bc03702e511360088431011d112e015807301121132209cc4108262e9220cce910eee11ea209c16b16a50ec61d88033005a2c8a1d8cb9500562ce21c1c0f317e90df659c8b4f16560dcc58f43798486105a1b1c35d009e125424b86a90d4e1bdc3b780810a560ec41e48c48867331542cd8bf4862f03d44a541ef87922f720eac3910a1904be3aa880a821b0ce40658351041640ba03bc2930b55004623780770022010421e80ed9f86138c20b4011802219c433c846f00ee197422880ed03ce07bc08681cd1f86130c097410d8d0619c478b84e30b6d01de23790f50022125403b8ad713e6125c22889910bde42448788221021a006400d83c307062dbc2258b70821b06b4086418989ca3c5426585d081a317dc348401180ee24f423780770022441c4c8401180ee2b3c0ac849515ae27cc076814502fe004472882ff0b262aa2008c0110b6207dc0f380a701560444464407788de19e4338849500ee114420c81d501a2263c0a28189062e19720c4c2090bc2062456d849915f90c5e23780ed00ee114420c849503aa2d2c18b82a701a2263c1b1815903ee079c1938a9302fa0de41fd88c710de044417880a71ca10de603b8451092a03b45a5841903aa0c5c153846f01a2263c1b1814521ba2e6a1b1c14502b219e433881e7092a0fdc0c4865d064e16c45498359002205f41788e508313178423a8ada81a301dc5a58451092a075420c8317054e11cc4af820902b21a0c0fb867103ce122c1ac832712fe187c0c480d112e208dc14440d1867603443778fb4862f05640fb81e70d3a0bfc38a892b07ee0fec6758fad10b90a9e305898283ab43ec479407781da125403b82a703aa0bc40f3849505fe1de40ae42a780ee0cac145c803155a0c0c49740778516125403b837c851701dc195828b12562ab2145c23f00ef1a54076868303ce125403b877906120cac87981d50bee0824145879518be0fdc44f428b8fa20c3c6478a7e80ef1a5407681f7092a125c153828b21e607540ae85f702b208241bc86910e8e29fc56e8acb00ee2a042c442a78d0619c44ef890712a639fa145c6330d2a068424a849705162b34561893b08fa2a9c2fb815904121e1c3c683791256236c2098e850d8a0a9c1fd802b21622c9c038428b8d0607dc3388495092e0a2c7b18a8110a20c2c617844b186614a421585b7065225d424e428b8cd20a2c4978317065224b2145c209067e1a5424b84b50d3617dc0ac828b154622dc068857906c62bc2145c1590bee082434a828b1dc20ebc03b88c28d3743a44958aa4896b12d4552831706522a4225ac2090d2a103434181f70ce2079c2de81130a1e12d2334c69503ee079c24b8a43146e2474520892b0e660fdc1fd8067022622222d3c8cf08e2231a2c4ca4d08e22912226c04900b50df682c8ae882bb2a9c2388aae81db03b409e837d15be05742268aa882bb0df40ae81a116962b7c2b989f301da04f42c4869315c1162649e859303fa2b3c0ac849515ae05fc56f81f703ce05c471a86dd014e004405587bf0a1e23242c483f7022116262d6826b0b4d0df60ae81a1169603b409e867103ce12545b0841908e6080c56c89f112761a6411e8e4505e21e743a2853506b22a9a0aec0ed027a12540ae837d0cd23c7434d858903aa43cc0ac8495092e206c5658aaf07f23f3a40dc20908e2104c553469b8ace04f424b89f3158a2aa408a893d0ae60a64103881b038e143c0088b7a8cd303b421c846f01da19e433890ee889b24f41038acf02b21a6c209437d86fa2b7c24b8ac50ae603b409e832b0ace04545718b1b0d1a071c5bd80110a1e125456b8619159e122c57085f70bce3aea1bec495092e11341be8ac308e20cac565444d892a0cac78e437d8d320fe4076867103ce0d641788495065643cc09e81d5047b056451041d5929a24ea0aec0ed027a12545a5899112be264c5b088f313221a644c681591442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e18f832c8c7f18fc72c46918c92194407b468780c60a22341d0c3050919fe0f281f50225029604d80e480f301e454280a48cf300b426b8da68c4315a431084ce8ce30884274876687670f241d9856883ab075453246699f4608822eac3a3021d0f9e2ea828f07cd0d3e1a7829705362aaa0d3c4f9034d12b627484ac8cab02ac4c146478c8e0a64750464790820a6c4994623844601640f982e50792133a30fcf6f1fa1182e24486291ed1181618283b68bfb088c02c80ed12d60cda2ecc0631e2d165627485948baf24bc14c893e880f136c3ba87c0869f33e446542018b4a03f445f41a780661432022c4d7005203cc2d28a8f106a09d43a9874b0016011c02286cd0e361ab43b980af054a12a42038201060a0d3c5078743034e07722eac3e705362db22e8c16501d917362ed88a28b7f13dc2864595936a15922c9cc7519c916262948dc28a6f01fc3b6450d89ae2cea1f3c04909f200b426b83e68a13135c8678a8e87cf1e0c28b828d07cd141602484f90ead13fe26f90c2899304b401244b5832207320cdc19b08d112960528024893b18a4232435d86ba0d84701449980462a7a24bc1f305711256314846a891704e47c890de88f70be41828a7c88c7160c18487dd0cda3c5c42441ef842207ba22bc4e70039114618c813880c3018402e80ec8837170c20d4317805a0c5a226c4d51d05112e04f80ec87870f141e1854708d1063e076818f022100160028b00885b001452b4417800a1762209c0050e750f2600289d08767001432343b1800a22ba1c1c0050dc903be00280ee86fb00144a24379800a1b4a16cc00505b10d8e00285d4867300142e64337800a22ca114c0050eb907e600284fe83ef001455841f3800a175a004c005001107be0028fd4826f001409b4057800a015a0f3c0050c4506e60028504822300142df40f7800a1a1a076c00503f1024600285d517b5023e00281b90b7d016e182859480a7174c75b4051959223341fd8ae0809f1ab4615401386be08640488968802310fc2608f16801f170c19b400581ee004c02d8243000a004426b8111009e13a4110801b06f2010412083b1046e003c02980ed16222fb415a83250615004602d8013046e07dc341828909d2088400c8f9f048600140278011011e014c0e5804100a2003c24b849521b211340768c5917ea118c6248bd909aa170c1b082650a110446008808f00a6072c009805b048601040288005046e003c16780f7166e42c437f86c30ea2237c405838281ef016c02084e90442005c008808f0cb6326c78281f30ad214ac0098243046e003c10c80050482104c22680ed16a62cf41b18b390b861bd202dc011011e014c0e5801306f21a0c0fb867103ce125c02d80f71e820e541cb800f000a0ec402781110b6e042c1448221002e006400d8389098e132412f822905720aec0f7830d166e0df2114c0ed0451044607b8395000a013c009837900b60e5c1d884971e82003c008808f00a6072c076868303ee19c40f384bf09863c140218021072216d4088828903de0ae4114cc17085a2cc20f7c44d00260b3c18482291b861bfc6088bf50ea228fa07bc013048203dc271805b0022023c02981cb0d0607dc33881e7092e16dc085876281ef004c12180130482016c008808f00a6072c226800501ee328c6338c0b16f62d3c62a84d5190d03de00284d3009e004c341805b03e6104c0fb8495092e090411082370032003c144821901ee0ecc19c83370dee14ac297825f03dd0ce63a487a7157e311419c8c2a81ef113407b43b3809e03b42e185e508c606ac1b141f386b60d74622405b802210bc047405383e6014c009837908261134076868303ee12541218241008200141d8804f00b6088c10c8289076630445f68c0b165a2fd426a90df166e202c1ad8bff0e92047c2e186f7066e1a9c2958bcf0102097a1d9c6710d06004c12185b7000a010412081f703ce0ecc59c833918aa0f240858b6b04d603cc43e43c9889a010462c80ed08c6170c1b080130486001426a804f007a105c7b98bd91892099c28443b383ee1a0c11182890026090c002804f06f2090402083b10ce216dc226864316222d3c2cd83b3007a105c7b98b2b1682099c86943b38026090c002859b048207dc0f3849702162c7c6e1826b0612284450b89b31222161c4e5405380a60014121801280a7014c28783770026090402083a880a707cc1d984d500a50ece2268ca301ef30440278013082611340208c5915a63f9c55f405380a6143c0098379082603b41cc83a50762118c55f87490ea61aa474286c506c6004c07680f7046e003c76987ed1f1205642fe865486c7125459890df1689014e027850f00260de42098011011e125408f85c307320e941d88237001e0864029844b07660d8c24487a70cb62b4c62a43b380a6086408f804f06ba125424b8abf0dea1d24586852b0eee1a9c20e808107660f245a0444b823e0d7424a849717ea2afc37a87490a561ddc353841d01020ecc1e48bfa830f061c53b442d809e004c1bc80ed171a00ac26b880b161a2fb220bc03d00261a0c0fb8221098208dc144843e8027004c07b80ed18261a0c0fb84e3082e0c64110823b00320a2412d441781ee004c2718f1717aa03dc5b38245166a1a0c0fb81e704762ed41448bf1021609c413280f310d5004e07b849501da) (ReplayFast.packedGroup 6 0x3c5c1ac84c30cd611ac0f9436386820d640f0836301ee0b94191409580c6101c1a08045042a00f487887e91e2e160c2318233098219b433586a1046210fc04a8325016a072c0e3896b1e46051e09c843c812b2974060833305b20b8c19140638fd200f40318407068202fc05e8213003e151a031c40700c60cac01e8341012a150481f884502ca1262031c407042a039c878803d068201142b38a5d0a820fdc20581050932054478b84bf09a213042618063066e3bb412482f106ae164c19280b50396071c30180f70c2a18c42338411001204dc0128043028e29244458563160e2a1c5508af515f21a3c44845638b3e158c2f386b514e208244a345639512161c4aa4147808a0a3c2b185d7028e17665318a3114c2075c51245d79242245c49181d71231051e34c814704123ec403884a704ea1aec3ca8e850bae1b542aa8cd51b41175e515830f14d1158e02285631496179c5264593a07e21140b2454187523c5c25f8eea81cb008c072450784220732256c1b9066d11ee325847a8933042408280ec880f01142c943b18c0203da1b1c675063a0baa13ec489084a23ea133cab7157507ce211843c8243211401d40db84f60bba022c04502423d8c73881e301b608dc3bc40db808a036c0f98f470d3e0cba0f9c0db008a04847b1832f065a196c0f181eb2209036e02281211ce208bc7b181eb0b020d1c06d869f114a3d1c0f98a8281b7048406d8363066a01140908e7104563d8c0f58f470cd60c8c76c89250616010413e80450b7204847b183910eb210f40e5826686c701140908e71045608bc7b181eb09d20c7c19182210036438c15c431f8a7a18ac26741218242011401c8670852f132c130427387f62a8a090c0450b02048448584e904e60c9c361822084e716041d8890a82430114139869f1e8e13a42a08581068e192407b86011386088418580170032006c124812104f60ca418f840d042d09ce1978259063201141b18249044608ac1d885b904e60fdc203829714d624bc5568e591551101e4668843116e176c44c43b189d243121b1c23706163a8c2eb81f109d20bbc3368f4684cf0bf43958b890c8e09ac26e83b082ef0824420405f86c610f2022c05f01b6011402081770e4609241178f61081e022c1d4404f8762099c6df8cbf1b7a013c6e043e79b8a099c729438384ce354a0c5c03d017905de06d80d71f06176458c40db807208e44ab8284808b017c25681771ffa1c8c0c5826f01760a1c06d88f7008201120c5cf830cde168a0bbc05f02ee3fc4124822301763e0c0c5427d8e0608b67d18f3082ef017c11b8b9f069d017e0bb827d064a017c01c82390931017e0bb827d064a0cac1c985cd1e66084c7fe84ad1dae017c124822d04f60e0a1c9c4ed136225241104383808206841a3838316160bf4203826b005e33847208e4f1c8e03cc40580870d550bce6a08d4907ce32b213ec1771ffa12b4137804100be09f4124803905e6088406b84d101f60924585850704d6367c7208e4f09f200c41b887490e963a143568cd50a2e390c1c98cee8a0f342c6988d371a7213e42cd8b5a8763390c7208ce1009e393a152cd3f1956351c0278d4284fb09f411c817700be01047fe84ad04de0ec407d804586922c2c152826b1c82338461e8e4f1876135c02242a59a6234dc6538d3909ae202c2cd804f0ea634cc38d82a51e420e4469a4045809e011472183911c95101e5858d311a6e329c69c872b0b363d041c883cb1a6a3c8420343b19dae00f43e9405f82ee08dc05d8977008209041a3828901b60ec4805805f0a0e1d8a02fc0bb0512402c02f87628d0f03cc000464799b638f47208e3f1a6200ac4ac4563996e35e46bb85631b09126611084c100c61264130425784ae2e222ebc60101762674177417782ee0d3a12bc2fd058638a41358d2682ef035c179825702ee0ca458c85cd8eaa3c5a0bbc0d705e6173401e810f0bae0924111822b02ed175e06b823701760a222e6c0d705e608840318977044608dc11585cd021e05de1fb81768b9b018c3e9425781ae095c179c03904721a1c110425781ae0cd4108832f04ae0d1c58c803d0bb225dc1168025026e0cd406b8b1921e2072c02089e08317191c44382f30b9a062c38a447b8ca603da0bbc5d7162608040bb8a6b03a62aa2100c47b04011cae6988d37194e34cc2b1c643009d0bf667f826b1ae1080617e8a6a8317415439586df031608044e244ad8ac613a41108019095a159c32887230176269c1ac4723846e02ec14244ad895a0c9c09046f59a0209946aa468399fe09946a945639fb6425c86e84e9068e1a0c05d82490456088400d86f5050e07ac0f18723039a196c2b1832f1106132c15c88328e470cb419a8651092e229237ac4e921851a0e11b84e901761a0a300c6010bfe133a1c1c1bb0705013e025880b04ea1d2c14d804e857b132c15e4547916a02f40b282d88533151c07b4201a0aa1c8c3e685e903162edc1008e588317062c14c86f482ef0a6449581768eab130429945d18996180a18fc347063e17420bbc94f02ee2c0a3a3c97905091cee2a084ce8a1313dc28447338046059238ac897053629ba37ac29b1179173614b82990b991bbe5a886028dcb161c11e889c8dbb03dc19181f30c051b4e4a086d305362c1c581881913491b4e47688e51032219a361c0190241)) (q (ReplayFast.packedGroup 6 0x24fc1ff893c87630d141d847239c4e359c1618dda8a9303dc4bb854887fb232456283fd15bd027e0c8809e8e2b27d452989f28e0734640178d5c86ff00c41bf46f99326262c1fc89908deb06e426746e5897e23a22cac67d05dd124e0f98594821b124c08646d5806e3aba369c69714510f3e01883ce8a7300dc29c42a1806e0a8216cc69305b11b0e1018eca8d570ff47ba44cd8632130c26084cd04c106e611181b88b3b08642ce4683805a252a2acc5310ab119c619e89648303086c0c042a3806e0a8a075c33d01d5123e107848e8cdf22dc1398aa88c8f2abc23b89828c6b25ac1754631807e39da0f2ca0f03c91056570830115510e4e1c9894084c72ab42f38aae8333008c0cc8414813f027c131462f9ed2122217fcbc112260bfc4f4462b816a02dc012461f87aa07ba30ac9f713e6241c24d89ee86f30c741bc41ef866a07bc19745d787ee14922e8c62501ed0d3634b834c8b6b27cc40e89de8b2723f419a41b980b206e22b1c66b0cee16d20bac90713be27bc4fb820702e9151e26a85048a8300c4355836c8a6f18bc293452d99da3e4a0f2c1e5155d149e7b4846a89ff38646b082c31ba912b61a180ec893f13e437c90b088c7229c547440d8eea3c22202c3cd080a1d84423440786360bba1f3c649115507ce0f98529081a172a1c9c943125a075c493434f9b5a34641348dfc858f135c2698dfc851f00dc75e4265806e25ba12bc037040336ac6f682691a2d07ce03f884e80fb0804539403780fa095c1638037048608ec86e834f01760a142c4828f04ca1a0c75281f2869f095c01b807d09fd0bf630082ea800b0d04002833908790b9e04f852c853740c47514257806e090c12b425984b20c64135c60105dd095e05d826b00fa0b1c01b850f09c6091411d8fc30512402c14281e305ce3ff41ac86890d420e0c585834f064a0c6436982fd0536095c5db843108521f5c836879911ea235c24f893c869f00dc271822100360b1c5858fc307260ad412b42fd858e09ac01b824504760b9c1c1807d1ffa138c7e180bb05122c2c80581e306b21a8417e86890a1e1b4c1a78d7f0fae1e640a2898b10ba24244c8434f85fa05144bd429b858e24a414d883c85cf01f4163834e851f0b1c456830308c509ae13583a7006d09ae01b824300fa0b1c2318407115a370c01b84e304763f0c256832b064a164c2cf828f0bce0c0c0eb83e704d60c4417344ad858e118c0f98614880f00dc121803704760e0e3ee8f1680bf0ce402f436384261de2090c1c702410bce349861085b31a543458b04858f00dc13283a31f390ace2718fc284cb00dc12dc4e31e2d01f62948036809f18bc559403781760b1c16c8037008b1a7c2db403785b2013c03e82c704ca011429b8463115a0cac19381f306060acc184825b05fa00dc11c82e684b72f2412d83831ae10b6602782c70ece013c03e82c704ca011429b859308c622b416c85e706060bcc23c8b8885e7096c87883e684b73a7404b832504b50b66120804e858f3f6c02742b3808a118c45681f304d60a3c1558861054b0b1c392428d838a151a132c07f009d073e16c80c081df02ec2db404f808a073c02780ef0176242c30f41db803e1cca0cfc1bd05b2104c00b80bc81df013c13286a30682011407786490abe157405d80f70c02149c02782650d46073c077855d0abe195c05d8341064e192407b8601082e261c1fb804504ba0cac05f865b15ee163c178835503b6010486e8221002e006400d802704da059486080ed033e11940028a8309e20a941468fbd17ee0acc1798d0c8567135428b87ad0ea20dc437a82c31a510a96466884311921a5437285870565076e2ae855f0d460d0407b8601037212b45418235000a007c01090c10c6903be02782650d4601140778c9b0b5e0a941ac824903b613a40ef8213218a0d8c19942a5809e0994351834101de16bc18482a501ee326c27485d10ad10a9629e828189d215a2132c0450c3e073e02781cf1d11079649789fd1559073e0279097109d03be3518fb911720a0204ac1e503ea042a031c66b1129013e022840700c6073c10983250656159c2b1804f0b2622b418485e706b2167c336846306060f9c188909105d610c43c2404f808a150420381cf0656018c027810f07ee2b9c56f893f15a2179c23a404f880e073c19285630656018c1a08213008a11740778309021e0e442c1866d05d60c442a08063080e073c1958567012a166c0208513009e0a9430482651b9d0a3e14788b1051a28ca147c29b051e22120e7c0450bae073c7a7461586060bf20e7c045039d175e2b184070bae176e35085828baf01142eb8ae715be264c2a085dd127d175e2b3833300c6117420385630612160c33682eb0632025408783f7008a0a3c2cd8a4d1496291c7ab89708b3f096c12e801909820882135cebf04d5158e02285631e9e01142b181ce8b27337c14d828f1125158e022854100c6011408783f70b260a3c2b1891c8b272b7c49f858714f5158e50f8587148d1506525828f15c9118e48f829b051e20ea0f9c1f308c5149e12481b903b5118e48f81451da109ae451828d144d07ce14d828f0a4d076e12484e92155044619c8f1881cb04440a782ed01c9025604a81db1a8d0256132826b1b95018e2038063012a0c2401e90f1183e02fc45a8bdf017a084c0e380990fd2) (ReplayFast.packedGroup 6 0xcd4241843d1f2207342088e9903c623445408e7b03aa1c0c44a85b50daa0a3c16381be83ab00dc3fb81d511c6280c50a87a113c9097609f832e837f1d843d387ad1d0a1d44858836d1b1d04fe09f8bcb000a1a8c09f8327074603bc20483f712163d1c381829f06aa0c2445286d504ca2104161861d0b1e08dc29389891ba504fe351800507460d042048f47027e02fc58b88b5042606f467d8412827f1a8c1d18005121603bc1c884090b1e0c2409f8325013a06142448d1f1c3a38142848df8813b0d040ce8355013a236c7c8409d86ca076c04e413f800a0fdc1d283a307220c2435180ef0e06242c2bd8f470b1e097409f84111db2225430a82370daa099442082c70ec21eb43a8836d0ec504fe3518f47121615ec12e80ef0e0615f41a0858f087a0d741998213037e0cdc44a88a507261b541478841058e1d84416813f0f4e1eb44b0875106da36b22bcc7a115c5046e19f8579023523a649e894320222502472c3d102ee24c2454c8b7019a232240dc8a910362642075c0eb12bd238e49589de91bf37240428d3e90ab0e9442a47f7806e1fda452c9f713e6241c2c389c0912b346c69085bf1a311d8628b8c2b0ec10016120800490f702ec4b38dc28dbb08ac80543898176370c1a380f6800b001432b8388800b001443d830b0712196c27490dd044210f400d865116a21c5c2b290c3084614fc24286dd065921ee1c4800506120d0427485028a1b20b413a45038dca2d4438b86030d2113c64818900892f275c50943b199fa34941618d14871300142b34177841a05da031c9891c2900161c4869f15ee157c2948221002e00142d78502800b0e2434f855f0442009c00d8529046e018c78b90dd0aba163c2de83b107ee0c2c1a0832b092e196c0028a8309e23c5421e84110a46209c2868d691a4a06b444a450d8a1a35743b1c2c31ba5143628687628a4f366c6a682c31b15148e01b86148793237c48341d590ee21fc41c849b10f5018e33a867703aa018a1c4c529114a16cc1d4866b0cda0f241858453206a326c2a684e9046e43742b482210a7e005c00d838911f207ac0f8852705de108c15d843d08de09f40d081e515c2443c49e8523155122961e4830b08a6326c27485690e7614f445288d091bf27dc4e08e5913e50f26351845306120d0464d8603079213a426748db84fa0cca461cb510099053e0dd814e89cb139422985f0917f331c07a8d1881d727044f889f701d627ba413c8bf1c411b7602782df1db518e631c88f087cb0f241f2461988561e922d3c477119d08d60dc823486fb186c30c8a9283db088c02c85b30b5e07b41be419b88d2066c23280a112a20f1213dc5a7119108ce0798d0283db08cc31140a584f60292047c1ed011d112e01b844a86f319ac1bc40e181c23f722a2c483104d150e1a0854284ff151413f41e58516079203dc3430db901e603d8078800b1a8c002408f83be023a1bcc67706f114de0ce85368ae300b4286456f8ade15c437b48b19162245245fcd630586375a45cc57314a122ce0558d169163286c4e7858714290e0600c8380829b05340a58024915f277c62b89f48e171c2c45b48ad90f60a74508481b8412206a13fc27f20011136304844c915714940ae48a7819219c2452c34505be0f22451c31b0399113e2fb8159089e111a2cec0870b39227626b8b5c863b0b7c18e80f6912f037447183ee8d4b0d5c352489191222aa231fc2230c7d22564c6899511e611d44c845d98bb2287c52585871239224e11e8ad48e3f1a5430643f187e20ea2327cf611176193a01dc03b0e3e04a409584989123291c1498ade8c7b37d470a8cc90c7a364a432c86512c11ae6813840e8d1f1ae4858458da1c23c7c09482ee850f32bc66182c319a1037e06f82868a3b0b643478699160d0f961f280f681bb037428e44a5947e13747a243e5837216321c3c38707ca0f74252472994ce1ca220bc2b711de105a445ce950fd904c609882b8909f213c17a8303139919564fb8303120d158632a89df0ac227ca32ac8830ac21952442c0371a2d220e46480ab13211b3e2048efc88970834367409b8136112a437c70f0e261b6c0ee817102f23db2435c03711fd147e28f8ece8cab195445b428d817e02f400f828c90cf2abc2928ae2908300dc420484f92020bdc48948498a520922423ccfd01ea3582420cd671aa209a467e483d82d6357241dc9bd0c6d20de29890d0813b0274076480d849a2074406424d946e093454548338f422b3a418cfc71ef6317a417cf8f13e520a62618220904f10843d2482186e22964286481b841a080c41b451589b614547844803807a335a3f9c5ed0bde133a3e9cf27124d1e3679087f31bc91e1e2cc84a88eeb42dc5cc86fe8ee7136c64b476f83e602fa300c60105d11db66218aaa8c7b13e40d545398a72199431e44ab8aea12aa1a9c82106a617a458144c58e5a278a198d06d06610fe61fc84c487e30fc47a0476b8b32387a3b3c5991acd12b60e281bd01d904d614c83c0826304d409884ad056d1d8e6b282c31bb11d8627c8d908e67356c6f782c31ba117461e78daa86631e94198440d8b3210322a1c6a10ba10ce647783388533150c14c43fd8e660ff23aecd191bfa1d5e4038dac8e071c0c019803119f91d5649f8adf15ce20644c947339df22b1c465472b9c320b146b047259086))) (q (q (ReplayFast.packedGroup 6 0x10741d680cf07ad099e1d7844484bb1a8c7a3400f86c2003a072c1f301c908a61048738843f08245068170843b0ad415b8023052d083e1078aa9040e24f2107c20f1c6d07be0f78293164907be0f984b283d308ec122884883cb010400241cf8732001201dc1c7007501be0388e930df5002600481cf0ba900260e7810f0012437403740eb83e602742da406f839e00245c0845d03ca002401f8221098208dc0e7845d07024384037825f1dae25dc2ca830a80df0024870803f0442134457f8237039e11745c08593042a0c241ab80ed018a01bc3ff80e7072203ac01b828f0a1a0d3a037d0e1046e2bfc17880e70666013c244818500dd079611481e5163101be1c881e900de0de466586430a1907a60f9875483cb034c0a641cf82420026121800883333ce487b413b8b4a1daa098c5990a09042621783a8804f2ba42aa8ae48013009c84b800881831694309406f86f204ec679859b19e1010e245843c8013009c3f48f17097e01bc00487ef07aa064c19a81ef045203647874009833201bc0138f170986130426887e9007a08dc0828109087a104409b81cf061204c452e80c1016a418c3158009087e010c1fb80e708163bb429182870e4607a4286877b005637ec6e98dff1be637c403884f7043a17141af8f64818340fc06041cf866a07bc19780b512d6108c0988f91009e26843ad419980de009c01e81cb193a0854184903f108a03060b281ce80df009c78b84c309821fa401e823700de3ce428c8977087e10f40cc83d503ca03020f4c25d1ab903061ea8193087a0304194813921ed030621e8593018202642454199820a04240cc83570a8602420f2c2150656073a0ccc30b033207a4203419989320b744b580b50b2501be31980271e2e130c26887e9007a029c11b82f10396194c325848101822974049809703ca044c10a832d0b26066418e80bb08de07cc073821f00de443c507898280df01bc133421f843e2b7a133cd611bea124466441e5804e00f4060809714ba3c5c261849903ca0c240ed406f80de16646b28ccd092237ea037c06f1ace333c0b38c1883cb0cb42c982dd033106fe0f980bb12ee0272068c03703e636a204ec03713be1c044fa4027970207cc01384e900823b1c110843d00362d442b283e70a7e2022013cb81004e141c217809d1702009c1088507021e117436087c5046e0bc40f980e701a20c9418483570b3e105c1438723057a1c0c212839106ba20b428680711aba34646d688650d7503460878b810a0e121c23783f710ce23a40f28aa915c20344567409d821e0fdc01b809d02170c24452409d9702009c1088507090e11bc3e281f303ca224203dc029005e32ba013cf53046e104c10a830906ae009c0858b8108ba3b5c087839100f610f476c809d06660fac027409d81ce061404e836d0277190c22c409d99ea334c1618cb280f708543608357061208dc24488db06660fac230899b098e027403d4027842a042c5c0845d0d823b5c0f98633064e1ffc2cf8417021e0fdc0738391004e10f42088615006e1b54147870304ce20b41694027821e0e4422e8b8103e6039c212813b150a009c23282670c86143414781be88cb07cc01b81be88270cd422e82370c660cb42098f3906160bbc18c84648923051441a4465887a104408783f701ce0e44291846488b309d402580491b45104e240863308de043c1fb82f10826443c554893d08b22b82232c70304ce16d4321850d051d104e49582a70826260c0a2892e84cf099c3ae441383e624ac4c18aab096e24ba1f5c0d304be09fc26384cb0c0615221e8cf3b05e50db61b68df886f337e472f859b1cc10db66718e551a7a397c4b68e608697021c47042598a620962198c2b5056e006c41440eb81d627ca15ec64309a6136473240a181420f1213cc64304cf099c73284d91cc5099e26984d51ccd097613a8cae84b313642ad8eb51d61087e79b826683ab11940c241bf93e626bc4fa89f71382274c4f885750d323efa037cdfd1b3201bc667419d86320af47e4419ba0da3ccc130862d08c905de1e88176827f0f4447282051179046e1f5834a81cb04fc002843301ca03be34f881f0cb9039600285290b7204fc215843305e20fdc204839101ca04b463d837903360c2c19a8331023603ba0cdc12d06120ad41928f1e81cb10242488391074a0fdc09f842b08660bc4072830b066a046c197906d01dd046e3ac8a8081df06fc435827b06ba219c4558a4710562b84567811b127903965e485290b1e001417883410d460c2448583551e8e03bc43c856d0af61e6c10f80e503360c9414f819d04f622942ec83930daa0a3c19f80c920860814035886f04ee09e444a8269131237f20cecccb1c3e37e468f85591b65046e08d8ac4827f04fc0028f9a827f04fc1d18409000a21e40ce81d5017e22d412c825d0d3e322a12ecefb17be10f4245801111a109662c08bad007a2a7a0eac005074621e409f839107ee163c17881d50d3e1974077846f090e1c0c2b0889483ab067400283a320ea04fc18581d50b022eb4540829b050a07c419784cd04b1075619a81d5087a1e1486f823705dd07561fb82f108de06fe435886703ca232457088331551067600283a310f206fc0ce80bf0906200c7ca41bf8d3e1ffa0cec005074621e409f830b059e0e441d2840907ee163c178825d033a) (ReplayFast.packedGroup 6 0x68412381ad1cc203ec32c833506ae044207dc24119ce004c69f8dfd01e600dc05682470646051441c40b98172090467340b9817208dc6d040b9802634fc1218dfd1cc601240148dc901e6117c4b14013815a068412382431cc643c401e823704820c8c05c8dfd1b42339c5e480fb0132012427c8d751b92396c0158141002502b61208ce7046e36840248dfd006e090c73180ad1cce43c469f80f3062e257c79880190ffa1bfc85b826f0b3e097c19489b0815b37f401b824119ce08dc6d082470486398c2f08323015a34fc5e4803d1aea045c6e4827112c61bf438287a919ae396a08bcf17099a0b0c71740ad848e17841918dfd006e090467382371b42090c73180f3062e257c3fa80ad010e396c799887f0652179c44040ad805213e40248219015a1b1c74286a7216e40cc08b826f059e0ab40ce8e2e862f00a407980a7006e372446f8963177202b2129c3171a4603d41294317874606a2129c3a31c2d06a607980fd1a89068e40587530d8a1d2474284f9009242dc858889d20e2229c038417789ae1b82037c04b00dd026e273809b084e127208cccc51bbe37846f582531015011e04284db062e0d6c29881a9034600a484690d10f821a0c346874901d2371c28085750b5a1f0c0ee8119008e258209fc85303e620ba00bcb59002d02960bb813e80bb0174052438b806e20321bcc4d310410d4e7708352806b00d444b4375911618da0e7c5bd039e16da17cc209145d0a8e43c869f0cba17b42e342a189be14fc2948564844b01fc04a415b8c0a2002084cacf0af22b82001c15b00060e546c240038212361c0018d7702b60e5c1508cb682b70a8c11282f90212361c6c0815b196e35a42d08a3c85f335e407382f90006280217cc1091b0e000c6bb84db074e320c65b42a3874a32dc0018d770212361c1d18d850543015c6b44109821213a40ad823b06ea353c6b480bb006e092c15041099b0a089465b8d69006e000c6bb90971a0e03cc26b82f880070e7400140b19dce0ef2001c003073e32da001cd69000603f41bc40039b0a02c468390971b0e000c0ad859b006e21f2001c3791b0a02c468390971b0e166c269806707ee064c1c68d7910d230ac00187a71af61aa404c8e8b084e04241e583c28163361401b80a7005203cc1518d7b010e02c436486bd071e0e2c038804b1af10e3e01b806702b6360408785a510f90de61cc8d80854736141518d8702b6026a151c96d1af2166c07980a700ce056c1c5810f1195056e1128cb702b6361c6b482a31a0e0e3c6c285b912da35e402b8378871f056c6c38d69006e0a8c6838225196e03cc1ce8d7709b60be613a800b0d050a8e6b48037044a32dc0f982a31af60be41d7839b1b0203f41c78d7913b20f3443a438f85f20e3c1d7c15b1b0e0a8c6bd852f1ad200dc1128cb70b1e35dc01690d085f335a40ad8d87044a32dc6c282f900ae35da17cc15b217d0a8e01e81f319ad056e0ad90971a0d056e1128cb70b1e14a46c28d6901e6056c15180411aee19e417c42a3846e35cc6b480bb006e07cc7dc887f060221c20adcd6909d236141128cb70b1e353c02484f9054609bc1388d5702b63e7a17cc3911af108966b480bb006e08e46a782251aae0a861428904844b0e9c6c282391a9e13e41208d731ad200dc1d68fdb1b0e134c2cd8be512221e9c3d787ab1d0a1c6c3da8ec11af61d6c137822505f20a821d6cfdb10a90de61c58d7686eb430c6ab431f81ea325a02fc69f15ee15742af831f000a14a47e18fdb10923d041d485af0446016432d864900be1bd21b6c0f50a8d0c7e1ba855f04410a9e3a48e8515dd015e0168056852301641a18345068e0d0436b82a704e22f9c5e88be30b360aac546829116410a9e1a28341068e1b5c02c829305562cbc6108c1d09a6166c3c1429386860d1c1a08a331cea28b213fcd991b1234241e78d8e84a3374c6ae82c31bfd076e76080872125053e1f6827f07dd04ae095814e83830e6421e40eba12e01fc08781db141601fc0e086510c92425c32d81f307ee102c3728b51012a092427490dd09260f9438b90c30aca141c29f8f710a060b9418f80eb006e1ccc40684151b66207415341dba12e01fc14941c180fe17540e0807f074619fa0e0c23b00fe00241c1409b8a7e2cfa047c1db0135015629e8620800f0104718808f1a5e425c12d8e3b0c8638e40e08cd9047237746ce80370b3613e44c485170f4e1eac6e38e850f6a001c1288ec104de01520e0c0411c62023c69790971c76096c0e08e38811f0104718836d1c5600c4047824509c60acc11d8cd9044235b46ce80191bba00dc05d80f300da1afc36580b1168e021c6dd8e330a96097c30089771775023e0208e3100620db47158e3906f23364047880b1ada1d4c0b586c50d0e37721bcce39008238c40188fdb0472377471d8d9d0b362622047c0411c6243740478e3a826303d4098436d808200141b680411c610db671d82431c72090466c81c1805a023e6ee80578b36134c01b8571095e41fa02ace330eb636ea00bc2ed00aa005c04781c100ad0c8e1208008863f0c7c39d862306450d863858aa883d3090c0f440218036008445a8ab48577228c45a82ba85cf26bc69589f4857b14cc17381cc852f37b468b85d11bbd0a4e04a8008850f423c3db83a0819f047c01584f70d521ddc2b786f72166)) (q (ReplayFast.packedGroup 6 0xa6209ac0570269079e02b833883af015c34841d380ae11ea030c05700c106d602b83b2831f015c0c7409180ae02420d7c057085905d602b833682db015c360413780ae04da0b1c05703cd042e02b8f2281ef015c07b40ed80ae03b207cc29d07fe2072071cccf02d6359a04dc05705e2026c19580e3128223cc07c893d00fe0a0c00488d70bc21cb449c40f9840624f2071c09b064e0cac0718157067a0854178810b01f2265454c8ae1028a05f4155848d036a0b5c33183150e6a1cdc36d86eb03ba05b40d780c500ce3d42085c20903fa264207cc05700fe0a0c00485e1021607f407c8adf028a1a5427d410b93221be42c340f98d26051427d40e380ae0cac18482f114fa29ec4bd869303fa051403f80090bc2428453a409b86120bc4085809b113229f453d892714f20ffc62f87950f261b6c373832b12f602ac357409b8656026c421893f0612042c04e88f3017e02ac49e83ff1a3a103c402891d064e40a204dc2f102ae026c1958995028a2b9457090391475026e184810b0136232c071832b1325038e055881702fa0c9c54b409b8136082410288c8813703e434985f902ae0c2408582f10d420cac07183ff10ba0c3c0a286e9097a087c7dd88c708de1784312865d0dca026c00240f98612042c2c380e3813a0cac05f89911106051467e8327152a405c1558d14813b00dc07c89c1013a27d448380e302ea0cac4fb81ff12bd038e01b89f713f203e44e0816303ae0c2c4e980e3037f0c944af40e3806e091a04ec03713ee027429489f301c605bc4fc40e3806e058c07c89c10bf2038c0f9887303a6277c10582f10d69038e04e81bf045e14a401b816307ee270c2dc8453027e038c22b800483a706fc111852901f202ec01b8fb907ee0f220dfc1f301f2027401b900b105e22920b7c69f02dd05d60b1830b01f3058c04e8309045606fc07c852901760274115828903e205d417782a9050a092c0b18309037e03e401b890713be081c17881d313f21f1c39e873106260c644e941d3850a1a7c0fb89791e8d05d60b18309013a08ac0df80f9006e21cc4fb89df0cda27bc3d089f90a5205be02f8f4682c702ec04e817502c625dc115816e82eb00dc04e852902ea27041158fb704923f6c83a4175806e27dc483822513be0c140f98873013a27cc0e983f7027e03f47b0814106ee05d2112c529006e241c05d809d1ffa3ee44e089f307ee074a0fdc1d314d506d615582a482df027401b80bb13ea241c4e089f313ee18fc4bb4163813a00dc07c8ffd02171c5445240f9806e22ba04ec0f902c6027401b80bb13f2017c294890a81f300dc48380f9013a058c35180370176257c7d2836307ee042a07cc03702c607ec112814508ee05bc36180f9036908960f9887283f700dc4f9416382c600dc1734163813a00dc112895f120e0cac4fc89f70caa0c944e981d713820c242c1866d0cd627cc0b1820905aa11bc23889f10f4a151420881390c56185417583f703f5089604e803713ea0894123c9f9120e27dc2ee89f2844b00dc48389f70d42160c4e081ff938e27ca0fcc58714d507d634f8fca813b02740f9886a83df015c0fc81b9049107a61638274839f16e41fe414f859e3b620a0d0070eb6053a081cabf1eba0ed206cc14104761fa40818105075203647a0419d8e5637920cccdf909b6387a0a0c03d1e62040c12d811180ae0c8c12440d186b20a2a053c58118dd02563d986b080eb00a42cc836c80b307fc3c0863880af010402b908b17de01645af8b59170e0b148788c0e80b3015c02c8c0f2122015c8458bef00b2303c63f8beb057e2e1a02cc2470062015c8458bef014e135c02c8b430899015e84580a70a1e0164111867b0ce61a041a0805707124204124405783e6015c5d98037014e143c02c8223068e03441248bd3020e09c461885a5136d015e04a805700fe01d202bc34700ae2ebc3428673014e143c08841178bf21c7a088c3410b6e370a04ac67b0ce61a041a08095044a0e2204ac0a70a1e1a1433981ce80af015c03a807f012903461a08037068a0f8a04ac11700ae01d4053850f210101d6053850f00b2088c1244057814e091c12080751652015c0028be680eb090403a86850ce6029c28785b700b209c427c824709ae0d6c1a18345068e0d0404a82930dae0aac0688b1d169a2cbc38485c1056d03463428673014e143c2db824700b22db40798b550521029e0cc8111014e08941a383410b11029e08882430332050433d86730d020d040538bb316aa09140f4838901a22e3c0ce8b8a81a30d041a386730d0219ec1c480d103de05ac0ce8b2e83df0d041a386730d0219ec1c480d1006e01641a28bd3166609c40b489a9135a1c644dc419d86820d1c068803700b20d1416881ef137d06660a08b870222066463f8c0f058a090c5f7419997d62e1c12182bf17dd05061598110822f19ec339868106820e22088c111014e301401b83450682045c1f18c36822f19ec1a1868503ea19cc3408341048201d41968b190b6e0e22088cc05006e01641a1834716aa2dd460e8bb317c609c415789aa81f7135c7f440b98c121bea056cd2301ea385a009c247015a06840098d3f0172090467382371bfa00dc07980fb1aea3f0c84884c110be13341918111066a10cc78f8129033104461c0887f04c2179c7d540fb9bfa02ec0098d3f015a) (ReplayFast.packedGroup 6 0x23e294805f008a0dec151405b931a265404e808f13062644056899300b623ca056c08f130602b44ca898d0bee26441e9809d16fa1a5c77087410fa21844287852507ee1784066846f0ff2265c02f828c811f265447980b510ba02fc4af898d015a02744c8808f13261a8c57b898b07f608a42c3899712f6017c1938ffd0612167c100408f816a21744af899511e620141ff89710b0e023a05ac98d132a23cc056880f1022039c0f989931322033c14186f8815b23cc1818994811f3ff44bd407980be114a036c1a90159016642380fd0465014e314827b0f4a21742d388c8804343c421a809d00b202d421c80e702a2174c18d86590c9a195c3198703004210a474f88bb00a617bc047806d00f226544798303052e0b7c0a38577026901b607382cf0ba60c6c6918d091a323c243a487531d0a1b1411084030032006c0878ca507860f1c88883dd00da1fb41058d3280f306b40cc8db3100e387a029c7031ace354467e8d5d09b6201a010c5d30636016421c87030cae039c0a886331e62006c8888053180e0c341458f3505b601e408783f7048616d436a828f07220b1c010850d0eae346202cc5e10552195c00280a50ba613b4110801b180e07d402c811b00a6444404e81510636193410082db05ba082c3f2857704da085c07641f58ba613b4110801b180e0a2a08dc09d12be241c4ef814502360b2a0a8c5d3045903be0d68d60814b001405f408f8c9a19140dc82e503ee1fca03ad005118100160028657065601d45548075011e001405a832b014a17840778aad05161cb455240ef816a0cac385407582a203bc03a881d060208fa03ac00502a203bc03a80b5065602942f08525047e2df42f981468347239c0d1404791ce011a0eec8e70f75075e473867083a7239c46e41cf91ce1bc20e4c8e703b9070e47386b68377239c376416191ce1e7a0a8c005065603bc05a80a5082a01d42f081470be62df457041478c9a191407b40ef816a023c01b81470e2a02d4077832b000a221c01b82ff014a17843968151056228120a8c0b510ed051e1958005006e0bfc04780b5110e02942f089e510e2279c1ff84c481df00dc456408f83ea01d6047832900ea02ec002832b034203bc54e828b053e090c14b40ef873a01d2053c13f054101d600290f1014e01d40029091017619f419581a106521e1423c8f310082092400c801b107e44441758925052d029e33e80050656023c03a83290616424411b8f310f0a006c88882ee812b0fdc0e7408fa1e2001203ac659000900867118d671bfa36641538abe800b121c0478021000a02d41958095014e3ce428c832900ea0cc46e180ee814f023c1948095000a0cac053833101df249439940a7804202d4195805f1b8502560208329011e02542748005212e3f643c2801b143a04e417582fd0bfe14fc0774095811e001479c80410652025478b84c3007a029c175863502c2026421e80ef890a108a053c139143902563c2814705d5023e0108005016a0cac0d0808f1b8643740e383290082167c1458296811f1a7c294808f21ba16da047d0dd0a31008604a8005004219f428c85810b0a0ca40478ff120b608ac15e88c305d1023e01080050176162c2c080b50656249405383fd1bc9008604a808f004203bc047805f0041023e04a80051fe608ac79c83290e8d00860a88329000a0cac0d089250042071c0e18041013a3f0c14b84c1011e0982010c32b124a0ca404a80b503760ad415b80230042132c4f541bb800a027439941518652075c3a3822f0ddd052e7b08850812b196c04a852912e5025604a86530cb607241948005016a16ec80283fd013a0672083c2c51bc9025619480b5205501d60e9851f00890016002869f048607942db84870a3100160f2804100ea02d42078041046e001405a832b090e10f41858f390a320ca41c8813905de07c43c2880307e901d604e81e5046e001405a832b090e10f41858f390a320ca409c84ff05de0ff40f8878510063a5a002c241056600140e485191e7206ec19481c7027a0bc405a832b0342011401f80411f8608dc261804d06160b3c177814b02a207c454f887b0b3e09fc1268075012a041c2f49038849b0fdc2078387020e0f2c1ba8dae812b01d40838715049a0a3c04a9071117e210a083c38b054102de38a82a0800b2bfc00240b5855a43c416882af05560ab408280b5016e041c1088519065206f416a85cd1e2e3e0c25f85fd0fb90b56083800885a3425c15642af83960ab615681c900fe2c6419480d301aa035c5c0845d055a03ac01f82b31e623f0c31881111e7212fc08540eb8cae03aa156c48711a6141a155c2111f3a01fc08942a1813a16d2140c4150cde014418287f1108505760ae8aa883a314fc14040a18a7e157c150857f07b20f0405081d085430a842de42a589ee364214ec75f178d0a660d090e08527045440e876c8523012c6f0428d8ac63b3a142c0371ef1044e06c811284e3026c5054247806e155425040cf841205642fb86931c8a23647d887950f22012c3e8876902b217dc10488d909361a4c825873f047a3ec42e185130056033c51c4075997a36246db8db91b6a343c03a8db0844b000c3048d6480af015c746408f80ae023a0cfc057033d087e02b83228013015c004403b80ae00ea105c0570639081e02b828c83ff015c25641f780ae)))) (q (q (q (ReplayFast.packedGroup 6 0x5140a3418f811e14a40c7820a80a7231446482110bee014c8914211919e232413d82f8841702741d1801684071a4c2d64187835a061a0fecf911f2a0cb20fac4f901f507662fd84fd088d06ce29483da829b2b4446283ff159d03565238a4907fe2222069c21103d6034c06a814d0399063e181903881d707cc2b3909700fe2e0407540778aea01da06fd009208102f63e5870704ed024e3f483a8811302247498c2a809b07cc05f803d03e606cc0c78529000a088484b84c310f2242c45a8b85017a037c04981cb038a23440ff83a5009906ce29485ca835f35741628dfe831f14a40f9857b031e13bc85f80bf000a15a20c7d0970a5216e40f9857f007a19dc5ef876f038a0e942c0818f033e43c44ae82210986013446880e506c501360268b7705c60b74124419f83e602920cec02d131102e626a80b8831f07140cf418784d20a1a07cc34906a5009e01389f6811f02740c3893d031e24bc04790451e6d023e04780f9042206bc04e818f125e207449e40f9908624fc0c7892f01f224f20c7c907127a061c4a1808f127e06cc4218f0b00b6063c0ce891c831f241c49e81871286023c49f81b310863c2c02d8725031d06ce0c38943011e24fc483893d042a06bc0d9805b064a24b41c987e31ffa24720d9c20308ee1554123866513a906be49e808f07ee3e64450419d830e3ff41928392831f1f8c0c741138226043a0c7c3251259061e047893f01de24bc49e818701f2210a0c3c941000a016c49e890701de24bc047893f0a6a1d0c3cc809d0c823cdc40e893b08de24e431283f7120e03bc497808f127e001402d85350e821dfc03f8941030e17dc330850f00820ea41bb8443082211a4296843c830f24f4077892f0bc202744a0848f127103be04782711086023c04e893d000a016c077891d1ffa1f4c483809b017e22ca077c843011e24fc4028906811f061c077832b00b607cc4218907015602fc04e8041011e34942948d21128218240728d16811f03bc32c808e81df24f40c78187064a03bc1c9404d809a0aea0c7c94300b6411448386c30f261b9c0f98843030e1a8c04e80ab0366408c0ec8937089615fc4a94187831e14a449e892f03e602740c3805f0d3e1b3c140881c831f24bc49e869d0a5207cc421809d1dc21d0c3cc852512120fdc49b857f1302061e49781f31086250c4a087a1127105d620a881d013a2ab44978aa3106228da0b9c57707e5054644c8a7907fe29ea09dc32f000a0cb2096c1f302a1036e0f880da8183030409d40a18a7e15a42b28651014104a604e8cc4818708540618f9d07aa064c2d183830cda0bac0ba410784161bda017c02f110a095c01b8de909d23f0c0a381ad020e04a42b3410784ae041c0d78f14820f00dc12b8885005e37a42748fc3028e06b40948fdb020d04a6002805a820f095c2d785b309d23f0c01b8c9b08a61ccc42486230cd100be4428257006e196c4ad8deb1b5613a47e1821b010a15a40a3852b0a7e00bc6f1842f1bbe135c54787491d220eec1dc842507220e946f3811910ae3782077c30906c5018e878821e8043027400bc0171992018c70c84391ac203bc6f2816b086a008470a8df5047604a2077c01700c6386421a802104863852031c5e1002e018c0108e150466358400b80211c2a37d4664823b020e364a031c437085e17840ce87e91c2635840778062825341c46c940178482005c0fa8d60802f04b41d38e15073e09046f282c1002e3752093c00501da159a083c12d009238541218de5005a28fc3a487531d0a1b1403982f51c2a1fb41ca8e00804337d46648021020e358409385e109fe202c3a986c50e921ddc74282f1005a0d6c15482370252364c7088219049a012485b811f121a106c16986a700e60324102818682533b6411b82cf2162364a093ce19086243c411f8062820f04b4010850f007e10ac7088df51992202c3a48777075217842198e13020e05cc1c08f1f05da3754094812709d61124706899f07d2063c1aa8009042d041e6fa8cc9005a008401f842b1c22170c405874f0f1610cc709822d094a068423f82371b2609342c39070804337940838d61045e0b1470c802103f9041e6f28cc91bea202c3a586ad0e9e1ec4083812da1223862083c03f0c121f9c11684331c25005e6fa81071ac204b401c8de51e3e10ac2198e111c26170c1168e7d0f921d444318d1d1792005c315424d8d1e202a031c0631c32347401782f1008237d416184dd10c61d24742824d0a9a08dc12082431b2618f46648e15131241c464b90b1216e181c0b387290fc1093670c8e131a3a37d4431874d0f6a04f427f8e1718d636c4228843c80c7347401784291c22047c21884351c2613b468e8df500c6385c78483cf00b61d246d88005083217c470685cf1175018e6fa823707b6090c6c9858f00c508fe09e80ef0862384a119ce190486041a117c2bf1ba907d66f280391e6207d2116c63b1fb2385a114c3a907e2142a098c02909a604c2105c5f50c2e178c345816116290526010814881df03bc68e41fd9ac20b1415f8e19062237520fbc267158104ee09d8e1c83eb0b1470c41a9919e066657383ff15c502be07a80ae82a300142b34147813a356a08dce270c12388a07ec40913b207442dc40ed85e20d8c14540cd93ee292c5748a351dee0d4205ac43101c902b60fe83031d99) (ReplayFast.packedGroup 6 0x6a400b40a3801204ec29b83bf0315022e051819b1175018e798808b0401017e1b787490062135c1ad821b04d220dc12c851100c5011600e805f00a601142be857b0fe5017e294805f07320394294801d10f23b3c2198529003a0c9c12e8045053e00140cf805b01de05140a388410ca902fe19f8ef50efa172428d87ed157a418437f81c3024a1aca05dcc5f0f2e15ac06f40b187ee017a052c01d20e9025e3ad859280ff002405f40138012096c78b8057013a025c18484c3212e2f2487880131c4a359404c82c30396376484a82b88027015c04e823704820bc484b825b21e2010413c800917922f7c0528013043213e40018dff19a206ac55f817700fe1d22009c2370082425c05284f90026179c44e40138162004a04bc633013a015c11b8241212e096c878804104f2327404c80a5012e004c6ff80b18c7637e2052cd991b3618ec6ca40999c46389431d8e1c812f08641b587510e920d6c17884f902ee227403f85e30de6153c1538cce80ff0d6c7138c0d00c7164406b4057801202fc00490f11792010478b80250986072c02b8023012e026421e848b084606dc027866b1e1a04ea02bc009031500960528009801201fc0588025021e001401e806301a201040828382804b02c42ed800900fe064c075810f00c600f4058800500ae039c0688f170fd20e0c09d84c1045608c4313843f0b2606542208025013203f41e58a6d01760a2c047805b028e03646f58ded0286103207ec05703e603f437c821111ad04167b9822881b302746ef40b180fe002408780d9016201fc004861e816301fc00480b081fb015c0f9815b11ad035e2a7810681a716644c440d18012138c32f400d94aa003450340cf803a011203bc09d15c201dc46440ad899a0882045c265058a210203cc037069d01de3ed8a5a80bf00742dc4051803a3e6a021c567003b13a400e805f013a079403b8127008637840f9805106c619bc002858f0ad2431429f8dab1bc60f34047840503ee2b1203bc07700f213a41ec407783e602fc00e83f70086163c0f2809d0a52227c020828b00a9017e00e83f7008615fc4ec85290b7a1a7c0e840559a2e377c0188076803b00742048529003a010c2bf85bd0d3e03f200ec01d00430e94010401d8082027401085b1003a16bc2d9865b0086079427481b5009a163c2b4853f00aa19d421984830e0618bc03b81df01a101562c7848908661c0c0768076803b00840f285b1009a13a4021858f014e017c862801d030a0d8c076808a803b079427488490b6602b402f8c9b00aa15a42298f9111d6125423681ed0852077c0f5842b06b200740ba8732815b14fc02f8568814f38746fc8ccb005a38142df8df8811700bc1504043814e0e5c06990dd019e1a8c33681e5071a21241c28391015a07cc27490c50ad20134045853f0a1623e40f581f105d6010c237860b024e1e3404e88a881a702b427240cf872a0e4476e40ad8d3e2bdc053c1e51e820e5c42440779bc237ac2df8dde80c3054c0aa86b280af0084004c06115c20024047805700b606c45674061813a01842eb800980122aa403b808e80af001402b4077801207cc555820907ee39143cb87bf0f221da477a87950e4201dc167809d00ae002403f80e70516102c556882510462a8c056850f014e28dc2e4885b019e146a053c22b000a044402d85e1177901de00483f703f22ab202bc09d00ae0186004828a80af002402b812d0669015e0048061065e06440318009041e01fc1fb81f308ba2c6402b80d700ee029c06b810508de034a03bcaa915be045403b41058012083c1fb81f311aa1db45558179094101860048334807733a41628cb08013002403f83a301d60e64073809d00c20e4401d4061941601fc047809d073207cc0738027060633146ef839105220d9a01dcdfd199e388c704804b03d100261ab821500fe00ec22e8b8102da3b5c0f9809b0012079c78c403b80c606cc0e5810503fe06f401d821500fe0e0c03090f10c5604cc0e041b382fe01fc01d809d020a0854075839901ce32bc0c7804b1efe357a0c7cd67195e0d9c6ae4175854202741c5817482f315d451b412d800a04b46f683f703e605e203bc077117216aa0bfc08f028a016a0bcc293054105ce1a687410fa21b4a0b0c309116105763998151858a044e1608d5881f3099430486d481ab0d7c2ce40c3813223da056c5730405014e1d383a309c2148402980ad05e20a2c0a480c2815b014c1d383a3015a02c610a8112815b014c0d9852904160e5427085e10a1e083c0568aad15520edc30783f302e61f5c3cc84a308de11542378aa90c8e173c0ae40ad80a6083c0d98529041602741ca84e10bc2143c07c87fb0e862b944008ae10f320fcc0b98f3f0ada11bc2d48455004d014e294820b013a1784287818f00a640e430787d90e8a0d844468ee11191014e0c780ad0a52082c1d1839507fa401c06a84e10a42143c047815104260ff480380d5067e178481c860f0fae1e643e682d9085210c421c814d00a60c940ac85f70332081406481c902f202c40e6837d13623ba43d1816082a3023c19f85e12072183c3eb879907fa10a402d8431103605340298159033203243f581c902f205fc0588ad6815b063c294820b0bc2143c81c860f0fae1b7c10b8309000a023c0a8805b02ae02b210bc18f0656016c04784390423)) (q (ReplayFast.packedGroup 6 0xb1c00f82f1007602d402883f70b1e01140348525020a291c29480cf0ada024407e805d02ca002457085e10126127c3b2403b8b1e14a404e83ad003e03f401d80e5016a10a40ea80a6807701441fb858f0a5202741d6801f05e203f407280b50872029c7ca815b0076084c0348525021100ee00f858f01ca26c43c281a100a20fdc04e805d003a07340c684b5013e444411b84ed04fe09ac0bb80791149007e04e83ad00a2007c1cc839100aa03b4043805107ee0e441cc852901fa163c04481df0ef200ea044c62f08d60614053408780a20fdc022803b80d2207420a401f875a212429480a501fa024400f869f037204d4011c69f003a058c3ff401f80a2027405e839100aa03b419a805101220eb44248529014a03f41a486a3008a3c341ac8137037207841b2801f004608d40858f1f059e0e4418883990a5202741d6805d003a163c16380550e06021c25487ad0f5e1d443978371060e20f401d4087844a182466880891c150156294858f00a901f614580690542049414287430da202fa02ec05d006a0174120809100fa025474c824b0082027402e8529003a163c7118c031a4233346fd8e0f046e0dbc014835b09b6021c2978d970e921d3410c8c9700923a443da86a701d203c4503834b216a155c0a98183039e06ec08687110f3a01a47e384b90146291a03ec041013a02a40d0809100ba14a4120801d0b1e388c6908ccd1bf600a426d855903b601f2054c52901620174294801d013a016c0548e231a42090411b8041015633346cb87731bf502a602d80cb013a14a400e858f01be388c6908e0f0a5e02a486880cd808237ea065c09100ba0bc429483ab1d3202544f689f3019641dc4d780a311c5032e04e87710ed21d143c88ee1130a01a402289f8817f27cc0828a470266268a05ec39900a1026618180a0812b14a400e86d480bb024429480950042017203ecdb51d32383a02ec04d0122212404e80410a5200742c780511bd634846fd8e23199a00a426d83710ab21d4c6da86c500ba02640518a8100fa3e241c88e06813314a4026801d013a333469080291c4601046fd84db06e21d343da858f012215646da8e991c1e14bc2ab86331bd6212411180990d4601a405e8305011d026631980911d3202742948deb003a044414f815f00323cc404c80ed04f902f60668ac880d70c6410e859f1ffa04ea034c0e700d6024455180cb1552050c1068823104a027405e87910f2e15ac7728fd30052019c0478069155a02fc51b80d1025a07ea068c06b013a20944118aa901ce08340a180911546032c05e87910f2a1e5c2b58fd31dca00a4033808f00d22ab405f8a370b0214a406780a50e420bc4185826304560a6c15482c8817f1da477a8fc70b92216c0428223017e2bb442440bd81ce2aa40a186e3155901ae556808f154a056455480e702862aac34c820d094e1e5c2b587910ed21e54393877f0db602f404e907301a229ac03e8e59138a1f8411e804903b220ec035811d1fa6035435540d1817a28dc0738aa90286027436e80f6817b05d455580e71552208c412809d00c3023c2ba80c9067e083472280d1100a12ac43680e10f221e74034806b1dea3c443e58531010a01840c080bd15e501860e981c32162018437f40bd819205f40bd80bc828709cc048814282db212c722866707a1058e0b187f2827f0554048813e816b10bc05a4165803a3b3a09bc01d121504b67fd8106822300742db4107803a3f0207ec01d10f1033606680fc820300b40d140af805202ba07fc19901b1026e022809a812b006c04a40f781d6005a070c3ff13ba03fa06ec303020d03461ff81008143016c4fb80ab01f9006e020801d07b60274021801d0142005c32d84e903ca194432490dd03820e940f78221003603445a8842281a3010c00e841f099e14ec29f8f7103d605b2050d0dd00860fdc0c4801d03ca196c21e86490ca213a40508717021e049c0478e971ffe078c86f83590e660c140ba40a3803a0972049c2fb02e501de65080771ac90246204805080ef1d9c00b4035813a00d43f490f101c900d63f4807f000a06f40e581c703ca1a9401a83f7072203ac03b843d0822024404990df0e4603441498614812711ac0cb867707ea00f406e40918fd201fc0e381cb087a071442c83e103fe04dc048846101ee0b84096816480ef0fdc03f800505e2023c03b8ae11256034455640778bc20bc403b8acf1256161c552830914e901de16c904b0fae1f3c3ea87990f721efc62f8adf15c614e44f9403580ee1fa403f80050396071c0f282f1002e0254087814d011e028c16c81790bc226c42278ee906ee03840498111006905e60a685f703ca0bc421e841121be418439188270efa3c743e6859905e501de3f4807f000a072c0e382f10a1e014c03b83a3002e10f4087814d011e104416c85de80ef1fa402980e48013002403b40c38012030a0a6c009029905d60048360816f002405b4095801202520b6c0090d71056e004827a82ab002438a405d801201720a1c0090e1504ce0048882825b002458b412780120ff2092c009149d044600488b4821f002481c410780122132082c009119103f600488cc81df002446240eb8012103a073c009116d037e004887281b3002446740d78012231a068c009007a0c2410340a38012079403f800501460d5c753809d0026) (ReplayFast.packedGroup 6 0x8e00480150086007c04e8001022a0bc4013802307ee03fc09385e70fbe016c00381c7064a01d41324023803e00d40048015003e010c04e8001022a1474020802900f201ac01182508053002400f809d008200540218001002e090c13c80eb0796045428e802705e2008c00387030bce0dc43a486a90012023c57380d915aa082405d815902da17dc85988d880470bc409e8309011e410c510401f8012027400f813d002a010c0008115004e1474219808f0606223c07f8892803f002400a80430002001c0208057003a0574035802700520c3419981a1052e0b141124015813a00c400d8005002a10cc79c82370136163418540158062001400f802300fe10cc04783030142005468f402380fe345c21980231bd100c6004803301d60fdc04e800500fe007c018803b0722193c1ae8045801227d44f989af01be204c030403b801200cc07583f700820274002807f003e00c421e846f0722193c00d800500fe016c03e808f064e05142cf884080670024020809d003a006c002807f002e055402d803304820534087808f028a27ec03b8ade80670024003801b02ba01ac08780f904ad00c6212842b003e001486f83b1104e008e5bc805b026611cc05580d6803f0274011842b003d008e312848120da11a409d81df0d420d640f287fe803f189424080050046006c3ff85191e721a840fe806b0d36007a011c4810082006c0118df9000e120422480050c6610f4128801d0036000409c848b04f20c34061870300623462011c4810ffe1a8409d906d0842107c003804f1db20b3c019800109b20c3400283d3089218cc1b4836b00461d3c3c5847d003a001c0008369055201fc0148cfd1a42090485781a5194a040468440339ac60b146f48243048242bc0208e1d199636541268df88063008c6ae81871b59008e1b987891aa1007e003815d0b26025c185823701b60a2200ec50f048a007c154824300ae01ac00e8703000e1534014833b00620b146ae8caf108233f40118d508063095c09481471bbe345c6d58047052d00a679a82c51aba33f41b98d5080470dbc3a687b50ea61b343a48dc709b210041bf8f29211e0e840788ff8803f001c121815c801f13e4742800f2162053c6fb4007800e007600d8000800f001c154801f008237fc00e8e2509ae000c019802300ae090411b82f119a2366c16481f5049a1b6483840239b7214c42a68dff006634941328023010a423486884bb0c3606b483489351e35001e00f8db90006001c15f8def03ca000429880411bfe007471284d7006600a4692826500460214846830d097618cc0d083328053000c15f80351bdd008e6ff83731a49007e001806b000e0afc08e8def049601046ff801d1c4a135c001803306b60794120800119a208dc6cd821900923d2c4c481f5192e281c3a485910b2e081474286a7049a42dc063830f0e1e09da00ec24519a201046ff8003048608ec6f78d9b02d6012400d800109b6281a008c00901d500060088ccf04720044667839f000204846918dfd006209046f68d99074e388c0fa9091023500460009091003e0004008811b1bda2bfc11b80111b3200040908d231c4637f4163801d192d007e00081211a4600a401f80111c46302400f8dfd058e202c3a4874f0e96371c3d886ad004637b409780fb210612a46cc84af096213d42798e0900ca00ec713804b1bb6132402280811b6e17ac346804d01ea1c340ee861b04a9013614c8540809700ec7138023058237b2022c001007e02b201dd0910001008e00f8dfd0002048469180290022388c11b81f51b31007e000843b0022388c71384d50002048469180290022388c1cc806d071a01bc7044011873a143c1ca801f1c11000600080110486388a008c04500820b1c01d8dfd06b600046b38ccf00563d2c3a48e85009608dc6cc8219009207d485890b7003a41c4167826f0192348c0b480230022075c353808d1b6d012e6b3804b0586389a025c5e100820b1c01d8dfd1ace3d2c3a986c50e923a14022835b00020bc4667802b1812012c6cc8219009207d40ce90b1216e00740398693059e17e413780c91a46059c0b480230c1a004435387d71b6e02340e4404b846e0002022c001046e0104163803b1bfa333c64b8d988047047c08e8e1b1db2376a000cd670076333c6f6816b0056011401187530d8a3e240008e09058a389c1c890f100d90116022839d1c4501166b3803b199e05ac015838d1c123e2436287af017210d4713403b873e37f46b383a71c460b1c12082391bda36641cb8e0900761bfc3a88022807713e401987ed06e21d2c35682f71e5d008e6fe8d6700663ac471380531c460b1c1b8401f9c46012c6fe806700a6389c26e8a0704ea090c6f680e30242094a00ec4f901d203c407a80290092086460482c71bfa0d6c07d87c11312281c34987491d0a42c4113815720421ef43e187270392218409180828013013404e85290012028c00e80bd00d2017416383ad020e1a240b7805107ee163c1c8802304923a8c00f82f1018a145c29287a70f5a04145718ae10d521d4444d87a1210a202c6f8402380a20e442948009014602f411b822b124a015200fc4f90549002602883990122007c0048019044213b407240098012008c00f83c513620392011c0090a52033c05280510afa008c1ef400980a20e4400e809d00ba))) (q (q (ReplayFast.packedGroup 5 0x2c11b83f7006e0004007808f004e004401484750062402c62f820901de008c57d8a428007006c178805700060e740018053006e0072001c025000600240064025848a0092001c00300ce09140164003908201ac01b8033001205440014033806e32bc11d8d4d00920e8c6578059073a063a016c037000200f41cf8479006600b46ae4033806e0e9400b8479000225f43a586ad00661b5407c878680670e941cb8141006e0e940198016807b00dc657828f212201ac66882c11985003601b800c807301ac6ec400d827a0b140034009806e13b402081490012357415f8dd2801300dc006800919f9003601b84310002136c2768149001a05ac01c400d857e34546618dd7035a003201cc037004a0a3c03582bf1985009601b80410e060bc4000803908f208e41d28063002e01ac0d781511c4a034c6cd4009806e21040358009195e11e40128002801300dc00080411aba136c381836f0ea61d2c36286ad007a359401f8d5f0722005c03b805900121e1a01fcd651f120c0c37d403d84760e8c1ca8059105a01c200fd091003d00b62a6800f006e37fc03c803f085604ac2198df90c76022c6fc8df71be6119c0594025995e09040898146801f003c002817e801f003c012803721e233f40168147000a02640474025805a00dc003815d004a006c0358840805b005401b81e50002003c17886330bc2014c6b2802519fa09a41208041059a32bc03d8d5d046e1c741bc8d4d1dea1dcc78887748027051c007c4390029002e005800f0082331a007c0130016079400084d3002e166411b802d0fd204846c790f11e2e35745f287831bfe13043d3826f087e36b40078762805b07940008017046e01046c781311a31004e066800b83ca000400b84db0016333400982370099004e00b81e50002136c3e0874f0f1600b48788121046e38946b28d970586325c6ec803d07fe01fc00981a1039611fc060403d83ca000401e8013015a14542988db48017005c0f2800105e2166411b800b0242013c65c81a7195d013e016801306f1002e00b859909b6013c405802d033a1d4c3a583791a121b3435680f5095209d4231800b0fbe02ba027ccb913323292026cccd1a420c7c6cb404b9176052a004c00901b9009e0048026808f00244fa403b801202da019c009024d00c600482d88053002408a402380122b4200fc009002a010c00f82f1013a000408a802302aa00a401380310bce037c106872d13dd00c6004815502c100a6004815500860274000811505e214944ef402380120054021801f013a000408a80230eda207479b80ff08de11dc31d84710aaa016c01a813b000e2b6413283210c31) (ReplayFast.packedGroup 4 0xc48789c905ea051c014c14512be0c9424b402580121a34007863300360a540148000801b00645098a15004a0032011c04707fe008a00ec01f00a60072011c26f0045009e8058026805b3ff4013400f87fe2bac0074025828a0c0c0124027800626ba012c01f028d00761ce801c804720540224021841a15cc57883f9053a0d2a00cc0030075004617b8116801f0a542ba87130f861f2c2d682230a1e001c124400d8656257a004c003008d001e010813f0007007c004800f006e01040068043000601e40358250800700dc0078009001a010c00380030486359471286d5058600e2003c01b002200dc020800d0e06135c28783710e961ab40008555000609040058391046e001c6158d90800700dc00680090006051c6f7801904ad0046008801b006e0024020800d0e06000c00083790b32005c11b81471bde00bc00cc2c300d63742008c03700120104006870309ae0dc43a586ad0e9e1ec400180071b1a35346848ba91b3607943f3800100be0b0c6c4806b1b15001e01b800900820034381898903ea13e410c84d706e21d241ad801b0002154437b85e5000d003601a80568013006c878805309da088400c8041001e000c01b85f1085210c44d885c10012051c6ef82571bd6379c6f481030336097c0258de2801300dc02984790bc2)) (q (ReplayFast.packedGroup 3 0x274184801b000e090c11b800b004e0fdc011820d14be00743ca895f0fa20c9401085e7002226ea010c0090006083452f87970ad61e44398801d0d1a244c4e689ff13b6055c5df8fd320322884015802080470024001868d121e27245098023040a179c27d40238032000c014890e8037006400180010612027404780231392284c24b824f037d000600180190012007c00d800700820094016802f041a0ffc52f87950fa2213c094800101e6015c3c68d390746246a00ec0030fbe206448940018012000c00f884f028e04a4015802f0036000400e80171bbe154c6f583710e960e4435681191bc21e3c37d402f8032) (q (ReplayFast.packedGroup 2 0x27400b820d05e2007c0a28171072208dc6af8abd1a99002e00c80090006001c1848001121e285450989c9040a0014349895f028a13ec2f08014800f002400c80030002001c34c83ff08b6003c3ca802d0e4222c44278005064e004c4af8015028a178427882c8800f000c006890e80030064001800105e2) (ReplayFast.packedGroup 0 0xc06f808f0012006400180070002002c1ff8161000a257c22d87950db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29907 : (runProg 6 (evenMask 217) (s29907,get4 s29907 0) p29907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z5396 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6388 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R Z7532 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,(R Z4798 u86 86),Z194,Z194⟩,⟨Z1174,Z5629,Z1174,Z1174⟩,⟨(R u106 Z2380 106),Z6640,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3259 127)⟩,⟨⟨Z378,(R (R Z4939 u76 76) u86 86),Z378,Z378⟩,⟨(R u26 Z1407 26),Z5867,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2622 113),Z6891,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3506⟩,⟨⟨(R u15 Z630 15),Z5135,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1788 u36 36),Z6106,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),Z7157,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4356 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5435,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u106 Z2116 106),Z6442,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3151 127),(R Z7563 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4834 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1204 u20 20),(R Z5705 u124 124),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2476 u44 44),Z6710,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z4964 u76 76) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1482 94),Z5958,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6956 u88 88),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3566⟩,⟨⟨Z671,(R Z5187 u112 112),Z671,Z671⟩,⟨(R u100 Z1860 100),Z6160,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2875,Z7360,Z2875,Z2875⟩,Z3769⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4740 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z5473 u38 38) u102 102),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2204,Z6492,Z2204,Z2204⟩,⟨(R Z3201 u30 30),Z7650,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4857 u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1292 26),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2526 113),Z6790,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3355⟩,⟨⟨(R u26 Z465 26),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6000,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),Z7000,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3616⟩,⟨⟨Z708,(R (R (R Z5343 u38 38) u86 86) u102 102),Z708,Z708⟩,⟨(R Z1918 u102 102),Z6280,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z7431,Z2912,Z2912⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5504 u112 112) u124 124),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2329,Z6586,Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z7764,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4897,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z1377,Z1377⟩,⟨(R u113 Z2569 113),Z6827,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3439⟩,⟨⟨(R u79 Z550 79),(R Z5080 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6048 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u102 102),(R Z7088 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3663⟩,⟨⟨(R u79 Z743 79),(R Z5365 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2007,Z6336,Z2007,Z2007⟩,⟨Z2965,(R Z7503 u88 88),Z2965,Z2965⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4060 u76 76) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z765 15),(R (R Z5407 u86 86) u107 107),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z2062 100),(R Z6393 u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3086,(R Z7537 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4804 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1180 u88 88),Z5651,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6660,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3264⟩,⟨⟨Z394,(R (R Z4944 u76 76) u86 86),Z394,Z394⟩,⟨(R u84 Z1425 84),Z5878,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2635 113),(R Z6918 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3525⟩,⟨⟨(R u15 Z634 15),Z5145,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1817 u107 107),(R Z6116 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2850 127),(R Z7293 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4601 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5441 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6456,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3162 127),Z7576,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z258,(R (R Z4840 u38 38) u102 102),Z258,Z258⟩,⟨Z1235,(R (R (R Z5721 u38 38) u102 102) u112 112),Z1235,Z1235⟩,⟨(R u49 Z2509 49),Z6728,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u65 Z434 65),(R Z4988 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1536 94),Z5970,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6961,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3577⟩,⟨⟨Z682,(R Z5314 u86 86),Z682,Z682⟩,⟨(R u100 Z1867 100),(R Z6237 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2881,Z7397,Z2881,Z2881⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4746 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z5478 u38 38) u102 102),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨(R u94 Z3212 94),Z7670,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R (R Z5794 u38 38) u102 102) u124 124),(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨(R u113 Z2531 113),(R Z6799 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3373⟩,⟨⟨(R Z481 u42 42),(R (R Z5047 u76 76) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u113 Z2744 113),Z7035,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3632⟩,⟨⟨(R u94 Z716 94),(R (R Z5348 u86 86) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1923,Z6288,Z1923,Z1923⟩,⟨(R u49 Z2929 49),Z7451,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3848⟩⟩,⟨⟨⟨Z146,Z4767,Z146,Z146⟩,⟨Z1086,(R Z5508 u124 124),Z1086,Z1086⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7817,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z354,(R Z4901 u124 124),Z354,Z354⟩,⟨Z1389,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1389,Z1389⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6847,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3454⟩,⟨⟨Z576,(R (R Z5086 u86 86) u124 124),Z576,Z576⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7094 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3680⟩,⟨⟨(R u79 Z747 79),(R (R Z5371 u86 86) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨(R u26 Z2980 26),(R Z7508 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4155 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R (R Z5412 u86 86) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R Z6400 u88 88),Z2083,Z2083⟩,⟨(R Z3096 u44 44),(R Z7546 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4811 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1190,(R (R (R Z5674 u38 38) u102 102) u107 107),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6692,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z4949 u76 76) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1468 u30 30),Z5918,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2652,Z6934,Z2652,Z2652⟩,Z3540⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6124,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2860,(R Z7311 u88 88),Z2860,Z2860⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4617 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R Z5450 u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6466,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3175,Z7596,Z3175,Z3175⟩⟩,⟨⟨(R Z270 u38 38),Z4846,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1273,Z5727,Z1273,Z1273⟩,⟨(R u49 Z2515 49),Z6738,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3324⟩,⟨⟨(R u65 Z446 65),(R (R Z5008 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5980,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2707 49),Z6972,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3589⟩,⟨⟨(R Z694 u30 30),(R Z5319 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1887,Z6244,Z1887,Z1887⟩,⟨Z2897,(R Z7404 u88 88),Z2897,Z2897⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4750 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1046,(R Z5484 u112 112),Z1046,Z1046⟩,⟨Z2303,Z6560,Z2303,Z2303⟩,⟨(R u94 Z3218 94),Z7686,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4877 u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z5804 u38 38) u102 102) u107 107),Z1343,Z1343⟩,⟨Z2541,(R Z6805 u88 88),Z2541,Z2541⟩,Z3397⟩,⟨⟨Z512,(R (R Z5053 u76 76) u112 112),Z512,Z512⟩,⟨(R Z1630 u30 30),Z6026,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2757,(R Z7068 u88 88),Z2757,Z2757⟩,Z3639⟩,⟨⟨(R u15 Z727 15),(R Z5352 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1983,Z6298,Z1983,Z1983⟩,⟨(R u113 Z2946 113),(R Z7489 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4788 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1130,(R Z5606 u124 124),Z1130,Z1130⟩,⟨Z2351,Z6616,Z2351,Z2351⟩,(R u127 Z3251 127)⟩,⟨⟨Z364,(R Z4910 u76 76),Z364,Z364⟩,⟨Z1394,(R Z5830 u124 124),Z1394,Z1394⟩,⟨Z2594,Z6878,Z2594,Z2594⟩,Z3463⟩,⟨⟨(R Z588 u44 44),(R (R Z5093 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6080,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2811 63),Z7116,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3688⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,(R Z6356 u88 88),Z2027,Z2027⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7522 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4308 u86 86) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2105 u42 42),Z6416,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3127 63),(R Z7551 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4829 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1197,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1197,Z1197⟩,⟨Z2468,Z6704,Z2468,Z2468⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z408 1),(R Z4954 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1478 94),Z5942,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6949 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3550⟩,⟨⟨(R u79 Z658 79),(R Z5166 u107 107),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6140,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2871,(R Z7318 u88 88),Z2871,Z2871⟩,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4735 u76 76) u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5458 u107 107),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6484,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3191,Z7631,Z3191,Z3191⟩⟩,⟨⟨(R Z294 u86 86),Z4851,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5747 u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2520 49),(R Z6765 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3328⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5992,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2724,Z6980,Z2724,Z2724⟩,Z3596⟩,⟨⟨Z702,(R (R Z5325 u86 86) u124 124),Z702,Z702⟩,⟨(R Z1894 u38 38),Z6260,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2908 u88 88),(R Z7410 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R (R Z5497 u107 107) u124 124),Z1064,Z1064⟩,⟨Z2313,Z6568,Z2313,Z2313⟩,⟨(R u94 Z3222 94),Z7740,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4881 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R (R Z5808 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u49 Z2546 49),Z6817,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3433⟩,⟨⟨(R u15 Z519 15),(R Z5075 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1657 u88 88),Z6038,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2776 u38 38),(R Z7082 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3647⟩,⟨⟨(R u15 Z732 15),(R Z5360 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2002,Z6312,Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R Z7498 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4794 u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1154,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1154,Z1154⟩,⟨(R (R Z2369 u38 38) u42 42),Z6628,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨Z369,(R Z4918 u76 76),Z369,Z369⟩,⟨Z1400,(R (R Z5860 u107 107) u124 124),Z1400,Z1400⟩,⟨(R u49 Z2598 49),Z6882,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨Z618,(R Z5100 u124 124),Z618,Z618⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u63 Z2826 63),Z7144,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,(R Z6370 u88 88),Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z7527 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4037,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6389 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7533 u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z4800,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1176 u88 88),(R Z5640 u107 107),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2381 106),Z6644,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3260 127)⟩,⟨⟨Z380,(R (R Z4940 u76 76) u86 86),Z380,Z380⟩,⟨(R u26 Z1410 26),(R (R Z5869 u112 112) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2632 113),Z6894,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R u15 Z631 15),(R (R Z5139 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1789 u36 36),Z6108,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),Z7170,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4517 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5438,Z917,Z917⟩,⟨(R Z2135 u107 107),Z6444,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3152 127),(R Z7564 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4835,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1205 u20 20),(R (R Z5717 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2477 u44 44),Z6712,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z423 1),(R Z4965 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1499,Z5960,Z1499,Z1499⟩,⟨(R u100 Z2685 100),(R Z6957 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3572⟩,⟨⟨Z676,(R (R Z5188 u112 112) u124 124),Z676,Z676⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6164,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2877,Z7366,Z2877,Z2877⟩,Z3773⟩⟩,⟨⟨⟨Z88,(R (R (R Z4742 u38 38) u76 76) u102 102),Z88,Z88⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z5475 u38 38) u102 102) u107 107),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z2210 u44 44),Z6534,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3203 u30 30),Z7658,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4868 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1298 26),(R (R Z5791 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2527 113),(R Z6793 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨Z470,(R (R (R Z5028 u38 38) u76 76) u102 102),Z470,Z470⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6006,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z7007,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3618⟩,⟨⟨(R u94 Z709 94),(R Z5344 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1919 u102 102),Z6282,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z7432,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4764 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R Z5505 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2338,Z6588,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7766,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4898 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1381,Z1381⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6844,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3445⟩,⟨⟨(R u79 Z555 79),(R Z5083 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2801 u86 86),(R Z7091 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3665⟩,⟨⟨(R u79 Z744 79),(R (R Z5367 u86 86) u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2009,Z6338,Z2009,Z2009⟩,⟨Z2966,(R Z7504 u88 88),Z2966,Z2966⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R Z5408 u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z2063 100),(R Z6396 u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z3092 u44 44),(R Z7538 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z207 1),Z4808,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1184,(R (R Z5654 u38 38) u102 102),Z1184,Z1184⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4946 u76 76) u86 86) u107 107),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5882,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2636 113),Z6920,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3530⟩,⟨⟨Z643,(R (R Z5157 u38 38) u102 102),Z643,Z643⟩,⟨(R u100 Z1845 100),Z6118,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2852 127),(R Z7307 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5442,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6458,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3163 127),Z7577,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z261,Z4841,Z261,Z261⟩,⟨(R u26 Z1236 26),(R (R Z5722 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2510 49),Z6729,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨(R u65 Z437 65),(R (R Z4989 u76 76) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1542 94),Z5972,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2700,Z6968,Z2700,Z2700⟩,Z3578⟩,⟨⟨Z686,(R Z5315 u86 86),Z686,Z686⟩,⟨Z1871,(R Z6238 u88 88),Z1871,Z1871⟩,⟨Z2883,(R Z7399 u88 88),Z2883,Z2883⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4747 u76 76) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1023,Z1023⟩,⟨Z2300,Z6548,Z2300,Z2300⟩,⟨(R u94 Z3213 94),Z7671,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4873 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5795 u38 38) u102 102),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u113 Z2534 113),(R Z6802 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u106 Z492 106),(R Z5048 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1627 u30 30),Z6020,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3633⟩,⟨⟨(R u94 Z717 94),(R Z5349 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1977,Z6290,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7486,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩,⟨⟨⟨Z152,(R Z4784 u86 86),Z152,Z152⟩,⟨Z1092,(R (R Z5599 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2345,Z6602,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7832,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z356,Z4902,Z356,Z356⟩,⟨Z1390,(R (R Z5824 u107 107) u112 112),Z1390,Z1390⟩,⟨(R u113 Z2575 113),Z6860,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3456⟩,⟨⟨Z579,(R Z5087 u86 86),Z579,Z579⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6064,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7104,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3683⟩,⟨⟨(R u79 Z748 79),(R Z5372 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2022,(R Z6350 u88 88),Z2022,Z2022⟩,⟨(R Z2986 u42 42),(R Z7509 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4277 u38 38) u86 86) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2095,Z6404,Z2095,Z2095⟩,⟨(R Z3097 u44 44),(R Z7548 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z4812,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,(R (R Z5675 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6696,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1469 u30 30),Z5922,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩,Z3542⟩,⟨⟨(R u79 Z648 79),(R (R Z5162 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1851 100),Z6130,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2862,(R Z7313 u88 88),Z2862,Z2862⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4620 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),Z5451,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6472,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3177,Z7611,Z3177,Z3177⟩⟩,⟨⟨(R Z272 u38 38),(R Z4847 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1274,Z5729,Z1274,Z1274⟩,⟨(R u49 Z2516 49),Z6744,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3325⟩,⟨⟨(R u65 Z447 65),(R Z5009 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5982,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2712 49),Z6973,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3591⟩,⟨⟨(R Z695 u30 30),(R (R Z5321 u86 86) u107 107),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1891,Z6246,Z1891,Z1891⟩,⟨Z2899,(R Z7407 u88 88),Z2899,Z2899⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4752 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,(R Z5486 u124 124),Z1048,Z1048⟩,⟨Z2304,Z6562,Z2304,Z2304⟩,⟨(R u94 Z3219 94),Z7687,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z328 79),Z4878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),Z1362,Z1362⟩,⟨(R u49 Z2542 49),Z6814,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3417⟩,⟨⟨(R u15 Z513 15),(R (R Z5054 u76 76) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1631,Z6028,Z1631,Z1631⟩,⟨Z2764,Z7070,Z2764,Z2764⟩,Z3641⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1989,Z6302,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z7491 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4790 u38 38) u86 86) u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1135,(R (R Z5617 u38 38) u102 102),Z1135,Z1135⟩,⟨Z2352,Z6618,Z2352,Z2352⟩,(R u127 Z3252 127)⟩,⟨⟨Z365,(R (R (R Z4912 u38 38) u76 76) u102 102),Z365,Z365⟩,⟨(R u26 Z1395 26),(R (R Z5833 u112 112) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2595 49),Z6879,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3464⟩,⟨⟨(R Z589 u44 44),Z5094,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6088,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2814 63),Z7117,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3690⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2028,(R Z6362 u88 88),Z2028,Z2028⟩,⟨Z3018,(R Z7523 u88 88),Z3018,Z3018⟩,(R Z3985 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5417 u86 86) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2107 u42 42),Z6436,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7555 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,(R (R Z5679 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2469,Z6706,Z2469,Z2469⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z411 1),(R Z4955 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1479 94),Z5946,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6950 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3551⟩,⟨⟨(R u79 Z659 79),Z5169,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1856 100),Z6144,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2872,(R Z7319 u88 88),Z2872,Z2872⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z5460 u112 112),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u106 Z2182 106),Z6485,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3194,Z7632,Z3194,Z3194⟩⟩,⟨⟨(R Z295 u102 102),(R Z4853 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5750 u124 124),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2522 49),Z6777,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3351⟩,⟨⟨Z455,(R (R (R Z5024 u38 38) u76 76) u102 102),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5994,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),Z6981,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩,⟨⟨(R u94 Z703 94),(R Z5326 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1896 u38 38),Z6264,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2909 u88 88),Z7422,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5499 u112 112),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2314,Z6572,Z2314,Z2314⟩,⟨(R u94 Z3223 94),Z7746,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4891 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1369,Z1369⟩,⟨(R u49 Z2547 49),Z6819,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨(R u15 Z524 15),(R Z5076 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6040,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2778 u38 38),(R Z7083 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3649⟩,⟨⟨(R u15 Z735 15),(R (R Z5361 u86 86) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2003,Z6316,Z2003,Z2003⟩,⟨(R u113 Z2956 113),(R Z7499 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4795 u86 86) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1167,(R (R Z5622 u38 38) u102 102),Z1167,Z1167⟩,⟨(R (R Z2370 u38 38) u42 42),Z6630,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3256 127)⟩,⟨⟨Z370,(R (R Z4919 u76 76) u124 124),Z370,Z370⟩,⟨Z1401,(R Z5863 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2606 49),Z6883,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3500⟩,⟨⟨(R u15 Z619 15),(R (R Z5118 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1783,Z6096,Z1783,Z1783⟩,⟨(R u127 Z2834 127),Z7151,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩,⟨⟨Z758,(R (R Z5393 u86 86) u112 112),Z758,Z758⟩,⟨Z2039,(R Z6372 u88 88),Z2039,Z2039⟩,⟨(R u63 Z3035 63),(R Z7528 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R (R Z5405 u86 86) u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6390 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3073,(R Z7535 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z200 1),Z4801,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R Z5647 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2384,Z6648,Z2384,Z2384⟩,(R u127 Z3261 127)⟩,⟨⟨Z383,(R (R Z4941 u76 76) u86 86),Z383,Z383⟩,⟨Z1413,(R Z5870 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2633 113),Z6898,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨(R u15 Z632 15),Z5140,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1797 100),Z6112,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),Z7171,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4519 u38 38) u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z939 u20 20),(R Z5439 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6448,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7565 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z244,(R Z4836 u124 124),Z244,Z244⟩,⟨(R Z1207 u20 20),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2478,(R Z6717 u88 88),Z2478,Z2478⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u1 Z424 1),(R Z4980 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1529 94),Z5966,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u84 Z2686 84),(R Z6958 u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3574⟩,⟨⟨Z678,(R Z5190 u124 124),Z678,Z678⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6168,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2878,Z7381,Z2878,Z2878⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4743 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z5476 u38 38) u102 102),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z2212 u44 44),Z6536,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u94 Z3210 94),Z7664,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z300,(R (R (R Z4870 u38 38) u102 102) u107 107),Z300,Z300⟩,⟨(R u26 Z1304 26),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2528 113),(R Z6794 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3359⟩,⟨⟨(R u26 Z471 26),(R Z5033 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6008,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z7020,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3619⟩,⟨⟨(R u94 Z711 94),(R (R Z5346 u86 86) u107 107),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1920 u102 102),Z6284,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z7433,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1079,(R Z5506 u124 124),Z1079,Z1079⟩,⟨Z2342,Z6592,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z7767,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z349,(R (R Z4899 u112 112) u124 124),Z349,Z349⟩,⟨Z1382,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1382,Z1382⟩,⟨(R u113 Z2572 113),Z6845,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3451⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5084 u86 86) u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6054,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7092 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3666⟩,⟨⟨(R u79 Z745 79),(R (R Z5369 u86 86) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2010,Z6340,Z2010,Z2010⟩,⟨(R u26 Z2969 26),(R Z7505 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z5410 u86 86) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z2075 100),(R Z6397 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3094 u44 44),(R Z7539 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4809 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1185,Z5660,Z1185,Z1185⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6668,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z401,(R (R Z4947 u76 76) u86 86),Z401,Z401⟩,⟨Z1447,Z5890,Z1447,Z1447⟩,⟨Z2645,Z6931,Z2645,Z2645⟩,Z3536⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6120,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2855,(R Z7308 u88 88),Z2855,Z2855⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4609 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z949 84),Z5443,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u106 Z2170 106),Z6460,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),Z7591,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z268,Z4844,Z268,Z268⟩,⟨(R u26 Z1238 26),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u49 Z2511 49),Z6730,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5976 u88 88),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2705 49),Z6969,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3579⟩,⟨⟨Z689,(R Z5316 u86 86),Z689,Z689⟩,⟨Z1885,(R Z6240 u88 88),Z1885,Z1885⟩,⟨Z2884,(R Z7401 u88 88),Z2884,Z2884⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4748 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z5480 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2301,Z6556,Z2301,Z2301⟩,⟨(R u94 Z3216 94),Z7683,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R (R Z5802 u38 38) u102 102) u107 107),(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨(R u113 Z2537 113),(R Z6803 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨(R u106 Z503 106),(R Z5050 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1628 u30 30),Z6022,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2753,(R Z7054 u88 88),Z2753,Z2753⟩,Z3635⟩,⟨⟨Z719,(R (R Z5350 u86 86) u124 124),Z719,Z719⟩,⟨Z1978,Z6292,Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z7487,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4786 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1101 u18 18) u30 30),Z5600,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2347,Z6604,Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7849,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z359,(R Z4903 u124 124),Z359,Z359⟩,⟨Z1392,(R Z5828 u112 112),Z1392,Z1392⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6866,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3460⟩,⟨⟨Z586,Z5089,Z586,Z586⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6068,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2806,Z7106,Z2806,Z2806⟩,Z3684⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2024,(R Z6352 u88 88),Z2024,Z2024⟩,⟨(R u106 Z2997 106),(R Z7510 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4279 u38 38) u86 86) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R (R Z5414 u86 86) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,Z6410,Z2096,Z2096⟩,⟨Z3124,(R Z7549 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z225 65),Z4826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z405 u88 88),(R (R Z4951 u76 76) u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1470 u30 30),Z5930,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2668 u36 36),(R Z6946 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3545⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6132,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2865,(R Z7316 u88 88),Z2865,Z2865⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),(R Z5452 u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6480,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3185,Z7616,Z3185,Z3185⟩⟩,⟨⟨Z275,Z4848,Z275,Z275⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5740 u107 107),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2517 49),Z6745,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3326⟩,⟨⟨(R u65 Z449 65),(R (R Z5010 u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5984,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2717 49),Z6975,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3593⟩,⟨⟨(R Z696 u30 30),(R (R Z5323 u86 86) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1892 u38 38),Z6248,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2906,(R Z7408 u88 88),Z2906,Z2906⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4753,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1049,Z5487,Z1049,Z1049⟩,⟨Z2305,Z6564,Z2305,Z2305⟩,⟨Z3220,Z7737,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z331 79),(R Z4879 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,(R (R (R Z5806 u38 38) u102 102) u107 107),Z1363,Z1363⟩,⟨(R u49 Z2543 49),Z6815,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u15 Z517 15),(R Z5055 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1644 94),Z6030,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2768,Z7072,Z2768,Z2768⟩,Z3642⟩,⟨⟨(R u15 Z729 15),(R (R Z5357 u86 86) u107 107),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1990,Z6304,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z7494 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4791 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1139,(R (R (R Z5619 u38 38) u102 102) u107 107),Z1139,Z1139⟩,⟨Z2358,Z6620,Z2358,Z2358⟩,(R u127 Z3253 127)⟩,⟨⟨Z366,(R Z4916 u76 76),Z366,Z366⟩,⟨(R u26 Z1397 26),(R Z5835 u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2596 49),Z6880,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3465⟩,⟨⟨(R Z590 u44 44),(R Z5098 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6090,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u63 Z2815 63),Z7135,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3691⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R Z6364 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3019 63),(R Z7524 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3987 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4336 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5432,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2108 u42 42),Z6438,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3138 63),(R Z7561 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4832 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1202,Z5684,Z1202,Z1202⟩,⟨Z2470,Z6707,Z2470,Z2470⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1480 94),Z5954,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6952 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3563⟩,⟨⟨(R u79 Z660 79),(R Z5180 u107 107),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6148,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2873,Z7331,Z2873,Z2873⟩,Z3764⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4738 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z1004 84),Z5461,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2187 106),Z6487,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3199 u30 30),Z7643,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4855 u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1287 u81 81),Z5751,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2524 49),(R Z6779 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z459,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5996,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),Z6997,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3614⟩,⟨⟨(R u94 Z705 94),(R Z5340 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1911,Z6268,Z1911,Z1911⟩,⟨(R Z2910 u88 88),Z7424,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4759 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5502,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2315,Z6578,Z2315,Z2315⟩,⟨Z3224,Z7752,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z341 79),Z4895,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R (R Z5810 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u49 Z2549 49),Z6822,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3436⟩,⟨⟨(R u15 Z525 15),(R Z5077 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6042,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,(R Z7085 u88 88),Z2781,Z2781⟩,Z3651⟩,⟨⟨(R u15 Z741 15),(R Z5362 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2004,Z6320,Z2004,Z2004⟩,⟨(R u113 Z2958 113),(R Z7500 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4796 u86 86),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1168,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1168,Z1168⟩,⟨(R (R Z2373 u38 38) u42 42),Z6632,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3257 127)⟩,⟨⟨Z372,(R Z4920 u76 76),Z372,Z372⟩,⟨Z1404,(R Z5865 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2610 49),(R Z6887 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3501⟩,⟨⟨(R u15 Z621 15),Z5124,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1785,Z6098,Z1785,Z1785⟩,⟨(R u127 Z2837 127),Z7155,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3716⟩,⟨⟨(R u15 Z759 15),(R Z5394 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,(R Z6376 u88 88),Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z7529 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4048,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5406 u86 86) u107 107) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6392 u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3082,(R Z7536 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z201 1),Z4802,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z5650 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2393 106),Z6652,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z392,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z392,Z392⟩,⟨(R Z1419 u20 20),(R Z5872 u124 124),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2634 113),Z6900,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R u15 Z633 15),(R Z5144 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1798 100),(R Z6114 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),Z7172,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3742⟩⟩,⟨⟨⟨Z35,(R (R Z4589 u38 38) u102 102),Z35,Z35⟩,⟨(R Z940 u20 20),Z5440,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6454,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3154 127),(R Z7566 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z247,Z4837,Z247,Z247⟩,⟨(R Z1208 u20 20),(R (R Z5720 u38 38) u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2479 u44 44),Z6719,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3317⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1530 94),Z5968,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6959,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3575⟩,⟨⟨Z680,Z5191,Z680,Z680⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6236,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2880,Z7395,Z2880,Z2880⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4745 u76 76) u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2214 u44 44),Z6538,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,Z7665,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4871 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R Z5793 u38 38) u102 102),(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R u26 (R Z1309 u18 18) 26) u30 30)⟩,⟨(R u113 Z2530 113),(R Z6796 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u26 Z473 26),(R (R Z5044 u76 76) u107 107),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6014,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z7034,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3620⟩,⟨⟨(R u94 Z714 94),(R Z5347 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1922 u102 102),Z6286,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),Z7445,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3847⟩⟩,⟨⟨⟨Z141,(R Z4766 u124 124),Z141,Z141⟩,⟨Z1080,Z5507,Z1080,Z1080⟩,⟨Z2343,Z6596,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z7768,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z353,(R Z4900 u112 112),Z353,Z353⟩,⟨Z1388,(R (R Z5815 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2573 113),Z6846,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3452⟩,⟨⟨Z567,(R Z5085 u86 86),Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6056,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7093 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3668⟩,⟨⟨(R u79 Z746 79),(R Z5370 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2013,Z6342,Z2013,Z2013⟩,⟨(R u26 Z2978 26),(R Z7506 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4153 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z768 15),(R Z5411 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6398 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3095 u44 44),(R Z7543 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z212 1),Z4810,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1186,(R (R Z5672 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6672,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4948 u76 76) u86 86) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1466,Z5906,Z1466,Z1466⟩,⟨Z2647,(R Z6932 u88 88),Z2647,Z2647⟩,Z3539⟩,⟨⟨(R u79 Z646 79),(R (R Z5160 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1847 100),Z6122,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2859,(R Z7310 u88 88),Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R (R Z5445 u38 38) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6464,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3166 127),Z7595,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4845 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1248,(R (R Z5724 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u49 Z2514 49),(R Z6734 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3321⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5978,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2706 49),Z6970,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3587⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1886,Z6242,Z1886,Z1886⟩,⟨Z2888,(R Z7402 u88 88),Z2888,Z2888⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4749 u76 76) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1045,Z5483,Z1045,Z1045⟩,⟨Z2302,Z6558,Z2302,Z2302⟩,⟨Z3217,Z7685,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4875 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z1341,Z1341⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6804 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3395⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5051 u76 76) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1629 u30 30),Z6024,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2755,Z7067,Z2755,Z2755⟩,Z3637⟩,⟨⟨(R u15 Z726 15),(R Z5351 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1980,(R Z6296 u88 88),Z1980,Z1980⟩,⟨(R u113 Z2943 113),Z7488,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4787 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1129,Z5605,Z1129,Z1129⟩,⟨Z2348,Z6608,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7852,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z363,(R (R Z4905 u76 76) u86 86),Z363,Z363⟩,⟨Z1393,Z5829,Z1393,Z1393⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6867,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3462⟩,⟨⟨(R Z587 u44 44),Z5091,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6072,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2808 63),Z7115,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3686⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5384 u38 38) u86 86) u102 102) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2025,(R Z6354 u88 88),Z2025,Z2025⟩,⟨(R u106 Z3008 106),(R Z7511 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4300 u86 86) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5415 u86 86) u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2104 u42 42),Z6412,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3125 63),(R Z7550 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1196,(R (R Z5677 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6702,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3271 63)⟩,⟨⟨Z406,(R Z4953 u76 76),Z406,Z406⟩,⟨(R Z1471 u30 30),Z5938,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6947 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3547⟩,⟨⟨(R u79 Z657 79),(R (R Z5164 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6136,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2870,(R Z7317 u88 88),Z2870,Z2870⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4733 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z5455 u38 38) u102 102),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6482,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3188,Z7630,Z3188,Z3188⟩⟩,⟨⟨Z284,(R (R Z4850 u38 38) u102 102),Z284,Z284⟩,⟨(R (R Z1283 u81 81) u90 90),Z5744,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2518 49),Z6747,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u49 Z2719 49),Z6979,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩,⟨⟨(R Z697 u30 30),(R Z5324 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1893 u38 38),Z6256,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2907 u88 88),(R Z7409 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4755,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R Z5496 u107 107),Z1063,Z1063⟩,⟨Z2312,Z6566,Z2312,Z2312⟩,⟨(R u94 Z3221 94),Z7739,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z334 79),Z4880,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1364,Z1364⟩,⟨(R u49 Z2544 49),Z6816,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3432⟩,⟨⟨(R u15 Z518 15),(R Z5073 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1645 94),Z6032,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2774 u38 38),Z7081,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3644⟩,⟨⟨(R u15 Z731 15),(R (R Z5359 u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2001,Z6310,Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z7497 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4793 u86 86) u107 107),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1153,(R (R Z5620 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2364,Z6624,Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨Z368,(R (R Z4917 u76 76) u112 112),Z368,Z368⟩,⟨(R u26 Z1398 26),Z5836,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2597 49),Z6881,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R Z591 u44 44),Z5099,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u63 Z2820 63),Z7136,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3697⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2030,(R Z6368 u88 88),Z2030,Z2030⟩,⟨(R u63 Z3024 63),(R Z7525 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3988 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z5434 u38 38) u102 102),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u106 Z2115 106),Z6440,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),(R Z7562 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4833,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1203 u20 20),(R Z5702 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2475 u44 44),Z6708,(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z415 1),(R Z4963 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1481 94),Z5956,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u84 Z2680 84),(R Z6955 u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3564⟩,⟨⟨Z669,Z5184,Z669,Z669⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6156,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2874,Z7341,Z2874,Z2874⟩,Z3765⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4739 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 Z1006 84),(R Z5462 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2203,Z6488,Z2203,Z2203⟩,⟨(R Z3200 u30 30),Z7649,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4856,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1291 26),(R Z5752 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2525 113),Z6781,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3353⟩,⟨⟨(R u26 Z462 26),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5998,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),Z6999,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3615⟩,⟨⟨(R u94 Z707 94),(R Z5341 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1912,Z6272,Z1912,Z1912⟩,⟨(R Z2911 u88 88),Z7425,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5503 u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2319,Z6580,Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z7763,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4896 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1371,Z1371⟩,⟨(R u113 Z2568 113),Z6826,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3437⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6046 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,(R Z7086 u88 88),Z2790,Z2790⟩,Z3661⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2006,Z6328,Z2006,Z2006⟩,⟨Z2961,(R Z7502 u88 88),Z2961,Z2961⟩,Z3873⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4797 u86 86) u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1171,(R (R Z5624 u38 38) u102 102),Z1171,Z1171⟩,⟨(R (R Z2374 u38 38) u42 42),Z6638,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨Z377,(R (R Z4937 u76 76) u86 86),Z377,Z377⟩,⟨(R u26 Z1406 26),(R Z5866 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2621 113),Z6889,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3505⟩,⟨⟨(R u15 Z622 15),(R (R Z5129 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),Z6100,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2840 127),Z7156,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩,⟨⟨(R u15 Z760 15),(R (R Z5395 u86 86) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2050,(R Z6380 u88 88),Z2050,Z2050⟩,⟨(R u127 Z3057 127),(R Z7530 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4005⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29907 ok29907)
