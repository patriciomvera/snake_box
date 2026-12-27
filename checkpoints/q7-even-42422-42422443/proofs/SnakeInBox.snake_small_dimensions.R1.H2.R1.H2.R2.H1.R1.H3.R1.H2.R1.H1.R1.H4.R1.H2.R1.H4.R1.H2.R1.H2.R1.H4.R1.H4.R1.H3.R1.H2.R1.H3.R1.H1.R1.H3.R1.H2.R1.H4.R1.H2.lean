import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s34572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 882780299124572168) (lf 57349)) (node (lf 56628003282983) (lf 702640709391581200) (lf 891820483728162884) (lf 56628003282983)) (node (lf 12396716465226540187664) (lf 7896134304032744914996) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194347) (lf 81370236452884) (lf 16175194347) (lf 16175194347))) (node (node (lf 4899086345) (lf 3195245) (lf 1098986069003108364) (lf 4899086345)) (node (lf 29140480991253) (lf 8265069165716397735952) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 9150512907644345892928) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 1099000915765919782) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 95668450738216) (lf 909808495837659156) (lf 14161207443)) (node (lf 16980123829) (lf 8043744272225569259548) (lf 16980123829) (lf 16980123829)) (node (lf 1135028616763637916) (lf 8265105228598277226574) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056887) (lf 990900776048754758) (lf 1056887) (lf 1056887))) (node (node (lf 10537361557) (lf 112163072270400) (lf 1044956066809085988) (lf 10537361557)) (node (lf 57730333745221) (lf 123158993305640) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 990866691188293640) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 1098999263142862940) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597573) (lf 3457359) (lf 9002920909869565952008) (lf 1597573)) (node (lf 57727112241161) (lf 927820693310341136) (lf 1044942872938086468) (lf 57727112241161)) (node (lf 1089988771729391762) (lf 8855301946572114755638) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323209296) (lf 1098959680724262932) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624270987) (lf 3187075) (lf 1098999263142838284) (lf 13624270987)) (node (lf 100617327796375) (lf 864776894657396764) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776150) (lf 117661435084872) (lf 16644776150) (lf 16644776150)) (node (lf 8121032793) (lf 122610311200810) (lf 8121032793) (lf 8121032793))) (node (node (lf 85771907383428) (lf 4832387112) (lf 1044916484659019796) (lf 85771907383428)) (node (lf 1581121) (lf 1008901980485435432) (lf 1581121) (lf 1581121)) (node (lf 106390194929471083827036192) (lf 9150566962934502342742) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056431) (lf 1044946171204460618) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 113260637044808) (lf 8560181054193896308774) (lf 778263)) (node (lf 12175256455500754599946) (lf 1117012562409111592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 122606686879756) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 945830694041518088) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 8560280116893024223240) (lf 2483134469)) (node (lf 131403384938639) (lf 9150395787665754980368) (lf 945866977925791818) (lf 131403384938639)) (node (lf 5973254165) (lf 8265105215404137693238) (lf 5973254165) (lf 5973254165)) (node (lf 16577880243) (lf 5369225252) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 89619861667856) (lf 7231871355800711905300) (lf 9731956875)) (node (lf 991287) (lf 9150395794262824747036) (lf 991287) (lf 991287)) (node (lf 138003407790235) (lf 1008926169741606984) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 122607492759602) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 891810587452260388) (lf 14429905047)) (node (lf 125907840311429) (lf 927841584031383592) (lf 125907840311429) (lf 125907840311429)) (node (lf 942147) (lf 107764958093380) (lf 942147) (lf 942147)) (node (lf 8657969249) (lf 12818677840) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 136353133387896) (lf 108857020432426) (lf 1826959)) (node (lf 120960038027460) (lf 9298023799943902789678) (lf 120960038027460) (lf 120960038027460)) (node (lf 108807751456828358694338600) (lf 115455096930316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 8559955857719852957704) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 91262015537164) (lf 10134560903)) (node (lf 92487031319406406334308386) (lf 927820693310603280) (lf 120953527566416) (lf 92487031319406406334308386)) (node (lf 119311441748167) (lf 963875879145504832) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320629) (lf 7248535588) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956873) (lf 85764591607836) (lf 9002812830075578630164) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 1008892084880998428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369885) (lf 981902380201885782) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 1044942872669577284) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 1080962874132037667) (lf 111056043720740) (lf 3959644171)) (node (lf 1035941177349128326) (lf 963875879145439272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 1004393985495842824) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1099000918718709842) (lf 3219847) (lf 3219847))) (node (node (lf 15100813457) (lf 1135024766928781398) (lf 1099005860212703274) (lf 15100813457)) (node (lf 999912930287337614) (lf 8043645206227906461748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 137454927306954) (lf 105013292859412) (lf 137454927306954) (lf 137454927306954)) (node (lf 3391803) (lf 7231871349203642138632) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 8560172030501967134728) (lf 548869)) (node (lf 88859811084653856798556166) (lf 918820095554453520) (lf 9002902928456405270596) (lf 88859811084653856798556166)) (node (lf 7718232147) (lf 8265105214304626065460) (lf 7718232147) (lf 7718232147)) (node (lf 16040943823) (lf 1004418175557320724) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174032212100) (lf 3285391) (lf 118753162035212) (lf 79174032212100)) (node (lf 7852171301) (lf 8043744265628499492880) (lf 7852171301) (lf 7852171301)) (node (lf 794713) (lf 8855401031261475225664) (lf 794713) (lf 794713)) (node (lf 16712130775) (lf 122608700391466) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 98960543219752) (lf 990873288056635412) (lf 1220629)) (node (lf 2072757) (lf 9150566931048665137180) (lf 2072757) (lf 2072757)) (node (lf 778331) (lf 8265123242996786741326) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 108858899685446) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 981890277923381312) (lf 134148204101668) (lf 121506840682645)) (node (lf 48933703852041) (lf 963883575726948392) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 105012488142856) (lf 7986798663) (lf 7986798663)) (node (lf 3490065) (lf 1099005865245966440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597575) (lf 3244369) (lf 1044909887320621064) (lf 1597575)) (node (lf 7046766601) (lf 1134986279256391696) (lf 972886377069412422) (lf 7046766601)) (node (lf 5973368901) (lf 927841584031531062) (lf 5973368901) (lf 5973368901)) (node (lf 140753663541480) (lf 12818137124) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944059559941) (lf 3416479) (lf 801722100888141844) (lf 15944059559941)) (node (lf 1107989974220161174) (lf 1008892084880736284) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398278219) (lf 136353133035592) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 134153237332010) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98966516703364) (lf 13691805736) (lf 801731996492808228) (lf 98966516703364)) (node (lf 17248559265) (lf 864790088797028392) (lf 17248559265) (lf 17248559265)) (node (lf 141302345441441) (lf 9298167937122211463254) (lf 141302345441441) (lf 141302345441441)) (node (lf 2023647) (lf 1098989367538212938) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 123156241842248) (lf 1044926379995037734) (lf 1319063)) (node (lf 120410416455883) (lf 1135030259721961512) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755017) (lf 107764957872140) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522847) (lf 1098953083653816328) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 1098953083654602760) (lf 4630814725)) (node (lf 1974447) (lf 8264979093723850162192) (lf 1098989367538090058) (lf 1974447)) (node (lf 7852498965) (lf 8265006138411358617658) (lf 7852498965) (lf 7852498965)) (node (lf 9224480056519836713138) (lf 115461539381284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 9002758786880050085908) (lf 13892706443)) (node (lf 434217) (lf 864776895194464284) (lf 434217) (lf 434217)) (node (lf 9224371956933029609626) (lf 1080987063388209224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266875) (lf 909834883244310596) (lf 8255266875) (lf 8255266875))) (node (node (lf 172041) (lf 963877534318641198) (lf 1098976173398310948) (lf 172041)) (node (lf 1026932878448541828) (lf 1080963973643681832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 120959097626716) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 134155384815696) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 963883583041880142) (lf 1044946171204288554) (lf 2214830097)) (node (lf 120960038027460) (lf 7084369478396991160372) (lf 120960038027460) (lf 120960038027460)) (node (lf 1117024664621465828) (lf 122610042732556) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 74769609555976) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 118753161674764) (lf 13355835527)) (node (lf 100617462112403) (lf 1080943082922901520) (lf 134148204101712) (lf 100617462112403)) (node (lf 119311441649815) (lf 1116998268757803072) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641205941) (lf 134155384815652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 8117450179329202356244) (lf 1543675923)) (node (lf 138001260109979) (lf 927853683893977116) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 1135024767532761174) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 122608700719172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 864791194952532022) (lf 118753162035236) (lf 14698127515)) (node (lf 48933166964805) (lf 1116998268757737512) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 891787499385962504) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1044953867785855064) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 1080983764853276739) (lf 9002902918560800620594) (lf 319523)) (node (lf 53331750412361) (lf 9298023803242437673012) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788193594314408036) (lf 1004393986301149204) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 8117315064743311228936) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 7748524298456525225992) (lf 155659)) (node (lf 1035923583015338118) (lf 9150287701274697891856) (lf 107759387934788) (lf 1035923583015338118)) (node (lf 50033618214931) (lf 9150666023434607001652) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 990873288258060308) (lf 16040714415) (lf 16040714415))) (node (node (lf 9664798854) (lf 3506545) (lf 134148203872268) (lf 9664798854)) (node (lf 12148170901) (lf 9150566924451595370512) (lf 12148170901) (lf 12148170901)) (node (lf 66526963769417) (lf 9298140903429819285568) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 12818448426) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329107) (lf 102265520603176) (lf 7969939277134040809492) (lf 1946329107)) (node (lf 532543) (lf 9150666010240467468316) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 8855446074954330406990) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 111063492853834) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 1080971125838446656) (lf 8560090982201348735014) (lf 270363)) (node (lf 99135754491495030974873608) (lf 1117005965339246632) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577798375) (lf 1099000913752653832) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 134148204101727) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3162451) (lf 8117513223126915891208) (lf 1597587)) (node (lf 10994736881380117200906) (lf 7084360451406527102992) (lf 1098987168514834502) (lf 10994736881380117200906)) (node (lf 7852499027) (lf 1080963973643829302) (lf 7852499027) (lf 7852499027)) (node (lf 7986896947) (lf 107764957872164) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206980094170578948) (lf 3359103) (lf 81369229459476) (lf 1206980094170578948)) (node (lf 3691421737) (lf 6641611578635998052380) (lf 3691421737) (lf 3691421737)) (node (lf 121510733439179) (lf 1008919572671742024) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185305) (lf 1004410480989077554) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 450583) (lf 123158389325864) (lf 990883183660941348) (lf 450583)) (node (lf 614467) (lf 981883680853491752) (lf 614467) (lf 614467)) (node (lf 1153045214564941984) (lf 9150666044325327929434) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 118760074313808) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 117661435977814) (lf 8560262118987189125158) (lf 1269911)) (node (lf 129207314800843) (lf 6715425586424339398702) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500738633) (lf 108858027065356) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260709) (lf 6567707497755597504520) (lf 3260709) (lf 3260709)))) (node (node (node (lf 107762072748165) (lf 3178845) (lf 909808493555515404) (lf 107762072748165)) (node (lf 1974417) (lf 7600923328666862616592) (lf 1044950569250865232) (lf 1974417)) (node (lf 12544308438262711205908) (lf 1080966172667084858) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389599349) (lf 118753631862820) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 89619861930000) (lf 1044916484390076436) (lf 1187857)) (node (lf 8120705065) (lf 8265006121918684200988) (lf 8120705065) (lf 8120705065)) (node (lf 68725987057755) (lf 1135039055815114824) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 945863686705791044) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330573015638220111880) (lf 1080959579020197934) (lf 972885277557686308) (lf 10330573015638220111880)) (node (lf 98530627489893313900199942) (lf 102259413696552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 74773166129160) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 990907373118521426) (lf 17249018049) (lf 17249018049))) (node (node (lf 532513) (lf 1080977173353726030) (lf 118753162035242) (lf 532513)) (node (lf 100949364644900102929465414) (lf 9150404814656219037748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136355549880550) (lf 127556167467020) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277107) (lf 74772159692808) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3309923) (lf 91264834125836) (lf 1122313)) (node (lf 8929061901273753084066) (lf 963882480107700240) (lf 9003002015344788996178) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 1008918479602712640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 1004410480183771174) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422773267) (lf 927848736091652124) (lf 891794095449096212) (lf 3422773267)) (node (lf 16980123835) (lf 1080976071224852508) (lf 16980123835) (lf 16980123835)) (node (lf 139103322218701) (lf 1135026966556016730) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599029) (lf 909835989198389318) (lf 16980599029) (lf 16980599029))) (node (node (lf 8043618171440365453450) (lf 1008913531129298998) (lf 134148203872292) (lf 8043618171440365453450)) (node (lf 57729796874311) (lf 117653516124200) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1004413776705437704) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 122610042896472) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 990889780731052082) (lf 1466531)) (node (lf 53331750412305) (lf 1008905279020531764) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639378441600868452) (lf 882810540257738772) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506497) (lf 882780298319052808) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 9002902895471056437256) (lf 1106053)) (node (lf 22542605918217) (lf 837748699420753936) (lf 9002956971651933814852) (lf 22542605918217)) (node (lf 133605361377491) (lf 918839889314185270) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186217) (lf 1044957719029415956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885787659) (lf 3252619) (lf 1098993765584617484) (lf 2885787659)) (node (lf 134152566751380) (lf 9298167898639304491024) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 9150666030031676768320) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 122609640030250) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 434197) (lf 105557613084712) (lf 9002956945263654748180) (lf 434197)) (node (lf 1581247) (lf 95662343831592) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537232) (lf 9298239990318203011150) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105583) (lf 972888583004946506) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1116999922857476160) (lf 7969876236634862157862) (lf 221207)) (node (lf 1663051) (lf 1080981565829988392) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 12818087948) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 747672307484426248) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8117540244724680163336) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 7896017190651223769104) (lf 9002956972751445442630) (lf 11142328850567594852366)) (node (lf 7852417045) (lf 1135019268498227254) (lf 7852417045) (lf 7852417045)) (node (lf 16846332147) (lf 108858027065380) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 3539327) (lf 1044916484390027284) (lf 1140973575)) (node (lf 532535) (lf 810733699665920028) (lf 532535) (lf 532535)) (node (lf 121510733373595) (lf 981902372551442504) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933528) (lf 1004423675128807474) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159251) (lf 138549404860456) (lf 111055640805412) (lf 12282159251)) (node (lf 1663171) (lf 1135006070465789992) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 9298240000213807661152) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 120952655151184) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 123158993854560) (lf 1098976173398310954) (lf 1237135)) (node (lf 8634004080183119200394) (lf 918839888777314350) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 12818448396) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 666607517010395144) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 990873288056143884) (lf 4764803079)) (node (lf 32439284441139) (lf 8855301925681393827856) (lf 1044953867785797712) (lf 32439284441139)) (node (lf 48934106587207) (lf 8265069188806141919290) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 122610311200804) (lf 8389566565) (lf 8389566565))) (node (node (lf 10035389073414974177288) (lf 963877532305375248) (lf 7305712375291212873748) (lf 10035389073414974177288)) (node (lf 1531963) (lf 112160655605788) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1008919579919646798) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 1004421477313478724) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 108857020432420) (lf 3959660571)) (node (lf 127008023109831) (lf 1116994970222805032) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 1004384089891045384) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 115461539594322) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6510092321) (lf 1008923975214694486) (lf 134148203872298) (lf 6510092321)) (node (lf 113813078204559) (lf 864790089333997620) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742763) (lf 14966161420) (lf 7315742763) (lf 7315742763)) (node (lf 3178809) (lf 1044909887320260616) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1140924421) (lf 3228009) (lf 97861903990796) (lf 1140924421)) (node (lf 1482805) (lf 1117004867438575632) (lf 990910672525819992) (lf 1482805)) (node (lf 9076798001593970114710) (lf 7896134310629814681664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 1004423674323501094) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 891794097328144404) (lf 10403094675)) (node (lf 2072763) (lf 8043708243428550230044) (lf 2072763) (lf 2072763)) (node (lf 1135030266232520908) (lf 1117024662674407536) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249050845) (lf 122608834707526) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164982626875818004) (lf 1135007172595253302) (lf 1098993765584617508) (lf 10478164982626875818004)) (node (lf 57729259986953) (lf 136347495497768) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 945830694914506760) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 1044956066809110620) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1117024659922944112) (lf 9002983983354093436978) (lf 88255274414891845003001860)) (node (lf 62127843385361) (lf 963882482523619380) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 1004411578487455764) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 972852292208640008) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 7748515291257270468616) (lf 90117)) (node (lf 56628540203047) (lf 6641530507245635469328) (lf 7748524331441874059332) (lf 56628540203047)) (node (lf 12396716473473078771728) (lf 8265069185507607035956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194343) (lf 122605479264276) (lf 16175194343) (lf 16175194343))) (node (node (lf 40134926016521) (lf 3244397) (lf 108857020432396) (lf 40134926016521)) (node (lf 64324987412517) (lf 8855364976076177129488) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288983) (lf 9298086860234290741312) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 105015306240042) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 107214061027368) (lf 9002920916466635718676) (lf 12013756563)) (node (lf 1581213) (lf 8265105201110486532124) (lf 1581213) (lf 1581213)) (node (lf 1135030266232406172) (lf 8855401038958056620110) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1056879) (lf 1004423676470984774) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 112163273834560) (lf 1098999263142838308) (lf 121506572230805)) (node (lf 48933166948361) (lf 131955086458920) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1004423672310235144) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 1099000919389798492) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138823) (lf 3490127) (lf 945830694042075144) (lf 1138823)) (node (lf 2751766537) (lf 1008885487810969616) (lf 9003056050843736145988) (lf 2751766537)) (node (lf 1089990970752647314) (lf 9150449851752004452406) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132188991568) (lf 1099000914557960212) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13624369291) (lf 3219847) (lf 127550597431308) (lf 13624369291)) (node (lf 135801968418983) (lf 85766739132444) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 119860458373192) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950943320) (lf 127556167467050) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 98966516703378) (lf 13086818344) (lf 9003056024455457079316) (lf 98966516703378)) (node (lf 1441222253865320480) (lf 1116988373152940072) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 141302345474265) (lf 9298140915524447191126) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056415) (lf 111063493083210) (lf 2056415) (lf 2056415))) (node (node (lf 778255) (lf 113262784528456) (lf 909818389563260966) (lf 778255)) (node (lf 12175328513094792527882) (lf 1135026961187029032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642343) (lf 12818137100) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 972852292208394248) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 9003001974662858768392) (lf 4630618117)) (node (lf 1071961176664227982) (lf 9297969740255699828752) (lf 972888576092667978) (lf 1071961176664227982)) (node (lf 7852466197) (lf 8265123229802647207990) (lf 7852466197) (lf 7852466197)) (node (lf 16846315731) (lf 12818448420) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 107212047712272) (lf 747678907372978196) (lf 9731956871)) (node (lf 4362510377) (lf 9297969746852769595420) (lf 4362510377) (lf 4362510377)) (node (lf 9224371956933029675210) (lf 1080983764853276744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1099000916571226162) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 97861903990820) (lf 963870385950048390)) (node (lf 125358017388738) (lf 963870381587218472) (lf 125358017388738) (lf 125358017388738)) (node (lf 942115) (lf 115461539487826) (lf 942115) (lf 942115)) (node (lf 8657969217) (lf 7248535632) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 136353133650040) (lf 1098987168514752554) (lf 8191210140627507527822)) (node (lf 120960038027460) (lf 8265123225404600696878) (lf 120960038027460) (lf 120960038027460)) (node (lf 108807751488355205353373736) (lf 122609640030220) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260715) (lf 666607518889443336) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 107756703219724) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 963849490866438160) (lf 1098999263142838352) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 981890277923422272) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 14966161444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805715081) (lf 89620666974236) (lf 882786896194338836) (lf 10805715081)) (node (lf 12550824091) (lf 1080949679992668188) (lf 12550824091) (lf 12550824091)) (node (lf 12839492374438441861148) (lf 1008923977966157910) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084845) (lf 1044957722250641476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 1080962874132160564) (lf 945866977925742628) (lf 6107389979)) (node (lf 1035945575395639430) (lf 981890277923356712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 105012487602184) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 990910678095855704) (lf 3227907) (lf 3227907))) (node (node (lf 15101075617) (lf 1008926174237950042) (lf 882803388868755506) (lf 15101075617)) (node (lf 1071978770998050958) (lf 8265006135112823734324) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930667) (lf 81370236092436) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 7305658325498614562824) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3424585) (lf 882780301003620360) (lf 90119)) (node (lf 88859811120682653817520134) (lf 8043483056850111528976) (lf 972885277557784644) (lf 88859811120682653817520134)) (node (lf 5839151123) (lf 8265123228703135580212) (lf 5839151123) (lf 5839151123)) (node (lf 16040943791) (lf 972882532805312532) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174032212100) (lf 3375473) (lf 120952453726220) (lf 79174032212100)) (node (lf 7852171285) (lf 8265105194513416765456) (lf 7852171285) (lf 7852171285)) (node (lf 8120901705) (lf 8265123235300205346880) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 122608834625578) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556941843) (lf 107214463729704) (lf 1044916484390387732) (lf 3556941843)) (node (lf 2072733) (lf 9298140883638609985564) (lf 2072733) (lf 2072733)) (node (lf 778327) (lf 8855419053356566134862) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 122608834936902) (lf 1007711) (lf 1007711))) (node (node (lf 14832378013) (lf 981891934036115520) (lf 909818389160345638) (lf 14832378013)) (node (lf 57729796874249) (lf 981897974504865832) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 74774039224328) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 1099005860212703327) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3260753) (lf 74774039101448) (lf 1204363)) (node (lf 32438747488267) (lf 6641611572038928285712) (lf 990900775847329862) (lf 32438747488267)) (node (lf 7852466259) (lf 963870381587365942) (lf 7852466259) (lf 7852466259)) (node (lf 1990771) (lf 14965620772) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 3441021) (lf 882786895388770324) (lf 9887580933094851559428)) (node (lf 1107989974220062870) (lf 1080949679992406044) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961290) (lf 138552156323912) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283625) (lf 134155384815658) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 113262784528424) (lf 882796790993436708) (lf 1237015)) (node (lf 1597507) (lf 98960878764072) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942040) (lf 8855446081551400173658) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023615) (lf 1099000918181838922) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 131952334995528) (lf 91266713518118) (lf 1319055)) (node (lf 129206509478091) (lf 1117024657037197352) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273269289) (lf 107758515421196) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178789) (lf 666607514057605128) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 81366276538380) (lf 10000343173)) (node (lf 12953444497) (lf 9150422809263519252496) (lf 8117540281008563880010) (lf 12953444497)) (node (lf 7852302357) (lf 9150449853951027707962) (lf 7852302357) (lf 7852302357)) (node (lf 2007157) (lf 115455096930340) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 864770297587589136) (lf 891794094777778196) (lf 13892706439)) (node (lf 8120606761) (lf 918839887569354780) (lf 8120606761) (lf 8120606761)) (node (lf 9224371956382669815962) (lf 1117015860944044104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))) (node (node (lf 5972860937) (lf 981880387217866798) (lf 891820483057057828) (lf 5972860937)) (node (lf 1630279) (lf 1116992771199516712) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 127556167467103) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 972892981051457618) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346525) (lf 981897981551394894) (lf 111057922768938) (lf 4362346525)) (node (lf 14765629636) (lf 819754093060210740) (lf 14765629636) (lf 14765629636)) (node (lf 1117024664621465828) (lf 120959097602060) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 801715503818375176) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 120952453365772) (lf 11208417415)) (node (lf 133602945179827) (lf 1116971880478736400) (lf 9002984000946279481426) (lf 133602945179827)) (node (lf 135804116164807) (lf 1135012667535720512) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 105014500868134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 819744752848519196) (lf 8560172037099036901396) (lf 3422724115)) (node (lf 1126004372998078618) (lf 963882480913006620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766861) (lf 1008926176989413466) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025499227619420) (lf 1098986074036666436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698111123) (lf 112163273752630) (lf 120952453726244) (lf 14698111123)) (node (lf 57729259987013) (lf 1135012667535654952) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 1044957723592818776) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 1080983770423492698) (lf 909824986633027634) (lf 352291)) (node (lf 62127843434569) (lf 112162266218548) (lf 62127843434569) (lf 62127843434569)) (node (lf 1639371844329750628) (lf 105013292908564) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408193) (lf 8560036922513145774088) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7969885227341442498568) (lf 286739)) (node (lf 1035927981061849222) (lf 783705503087001616) (lf 1098986069003206724) (lf 1035927981061849222)) (node (lf 63227757748243) (lf 9298239976024551850036) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 1004423673115541524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9664798852) (lf 3539313) (lf 990907372917112844) (lf 9664798852)) (node (lf 16443154611) (lf 9298140877041540218896) (lf 16443154611) (lf 16443154611)) (node (lf 6510288969) (lf 8855446067257749012544) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 6375997482) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 107214866432040) (lf 8117513229723985657876) (lf 3557007381)) (node (lf 516155) (lf 810743593928343592) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 9150593980134220103758) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 111057050402890) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 1116998268757737507) (lf 9002812839971183280166) (lf 270359)) (node (lf 99135754527523827993837576) (lf 1135020364117164072) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 105013292728332) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 134155384815724) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 8560235080896750436360) (lf 7158066364012550996100)) (node (lf 1433647) (lf 810727102596153360) (lf 7969939304621831503942) (lf 1433647)) (node (lf 6241804309) (lf 1008918478931623990) (lf 6241804309) (lf 6241804309)) (node (lf 8255332403) (lf 107758515421220) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094371930116) (lf 3383707) (lf 945837291111481364) (lf 1206980094371930116)) (node (lf 450613) (lf 7084333436405832597532) (lf 450613) (lf 450613)) (node (lf 138003542139091) (lf 1080977167783411784) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360920) (lf 97862910869554) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 712727) (lf 131952334995496) (lf 1044926379994693668) (lf 712727)) (node (lf 680003) (lf 1008905279020367912) (lf 680003) (lf 680003)) (node (lf 1153045214564909216) (lf 9298239996915272777818) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067577) (lf 118753631862864) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 119860458373155) (lf 1044926380263669798) (lf 1269903)) (node (lf 120410416439435) (lf 7084360467899201519662) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 122608834625548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 7231790284410349322248) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3277149) (lf 81369229328396) (lf 1105927)) (node (lf 16174817425) (lf 7896071233846752313360) (lf 115455969345616) (lf 16174817425)) (node (lf 12544308436063285182484) (lf 963882482926272570) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 68727597867061) (lf 122610042732580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 112161125957648) (lf 81371108556820) (lf 9346855575561)) (node (lf 991297) (lf 8855301932278463594524) (lf 991297) (lf 991297)) (node (lf 53332555816989) (lf 1135043453861691464) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 945863680263340100) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1044942872669356068) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 112162668757032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 122604673400840) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 1004423677276291154) (lf 17248952545) (lf 17248952545))) (node (node (lf 794657) (lf 1117005968225271886) (lf 120952453726250) (lf 794657)) (node (lf 100949364644900102929465358) (lf 7084387492795500675124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355549880548) (lf 127550328922124) (lf 136355549880548) (lf 136355549880548)) (node (lf 3309875) (lf 945830694041714696) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1140924423) (lf 3342691) (lf 1044926379994693644) (lf 1140924423)) (node (lf 8929043885775664726162) (lf 981896878617214992) (lf 1044950569519480914) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1080976073640771648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 1004413778718703654) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 7748524305053594992660) (lf 5570453523)) (node (lf 1532085) (lf 1117004868243882012) (lf 1532085) (lf 1532085)) (node (lf 123709890863261) (lf 1080987069562355808) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599005) (lf 909835982755938374) (lf 16980599005) (lf 16980599005))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 990907372917112868) (lf 1286173)) (node (lf 44535120453641) (lf 119852807815208) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 105012487913480) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 1098997069152944216) (lf 3227913) (lf 3227913))) (node (node (lf 10773132748219717271556) (lf 1117015865977405536) (lf 1044932977064804402) (lf 10773132748219717271556)) (node (lf 62127843434513) (lf 1080962874132201524) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 882786897200971796) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 909801896485928968) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 909801896888844296) (lf 1138821)) (node (lf 57727112241189) (lf 864770297587630096) (lf 8560262135479863541828) (lf 57727112241189)) (node (lf 120410953375891) (lf 7600923349557583544374) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695761) (lf 105013293449236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 3424633) (lf 990910671452045324) (lf 5033271307)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 9298239982621621616704) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077785) (lf 118760074313770) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3557007381) (lf 107215269134376) (lf 972858890620960788) (lf 3557007381)) (node (lf 1564859) (lf 112161863352360) (lf 1564859) (lf 1564859)) (node (lf 106389051217826615441096736) (lf 9298276019115222040654) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105567) (lf 972888576562495562) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1135014321366990912) (lf 8560172046994641551398) (lf 221199)) (node (lf 50033081278475) (lf 1135024762163740712) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 6375637004) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 882780298318807048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8560262102494514708488) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 8043591143241168617488) (lf 8560262136579375169606) (lf 11142328850567594819598)) (node (lf 6241853509) (lf 7896134305132256542774) (lf 6241853509) (lf 6241853509)) (node (lf 16443662547) (lf 122608834625572) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 117660831105059) (lf 81371108507668) (lf 3154255887)) (node (lf 8120705079) (lf 918833290499489820) (lf 8120705079) (lf 8120705079)) (node (lf 138003407855819) (lf 1008923970718318664) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186392) (lf 1044940128856637490) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429642899) (lf 810743601377476654) (lf 5369053220) (lf 14429642899)) (node (lf 1728707) (lf 864791188308672552) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 9298276037806919712880) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 122610311200848) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 123158994116704) (lf 909834881834975274) (lf 1564823)) (node (lf 8634058123378647646346) (lf 8265006131814288850990) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807751488355205487820872) (lf 6375997452) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 7748299118475156291592) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 1044916484389896204) (lf 2617434119)) (node (lf 32439150206995) (lf 9150449830861283524624) (lf 118754504278096) (lf 32439150206995)) (node (lf 103366625961301253300994070) (lf 8855446063959214129210) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 127556167467044) (lf 8389566517) (lf 8389566517))) (node (node (lf 10035389081661512728588) (lf 981891930814890000) (lf 801722102901522452) (lf 10035389081661512728588)) (node (lf 32439015923739) (lf 927827290380369948) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 1080977173957705806) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 990899676537126980) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 819754099167117364) (lf 972886377069330468) (lf 6107144219)) (node (lf 118211393151111) (lf 105557948629032) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 105012487553032) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 115455969452114) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 1008923977362178134) (lf 1044950569250865194) (lf 10805813393)) (node (lf 131405532717199) (lf 918839889179967540) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 134153237331980) (lf 7181262891) (lf 7181262891)) (node (lf 3211577) (lf 74774038741000) (lf 3211577) (lf 3211577)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 1098976173398310924) (lf 22541129293829)) (node (lf 3557187621) (lf 1135019265948090384) (lf 1098997064119713880) (lf 3557187621)) (node (lf 1777753) (lf 8043708263219759530048) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 105014501408806) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 9002902902068126203924) (lf 12013707411)) (node (lf 16980074653) (lf 8265069172313467502620) (lf 16980074653) (lf 16980074653)) (node (lf 1008927827197264028) (lf 1135039061183922288) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16980549853) (lf 945864779774967878) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875817996) (lf 1135014320695902262) (lf 990910671452045348) (lf 10478164982626875817996)) (node (lf 48933703852101) (lf 138546787188776) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 1004418174752014344) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 1044957723861254236) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 1117024662070427760) (lf 9003001997752602951730) (lf 10773348927598900822020)) (node (lf 62128917192721) (lf 1008918478797406260) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 909808494965243924) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 1044909887320309768) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7969876220142187741192) (lf 155653)) (node (lf 56628003266567) (lf 7084252365015470014480) (lf 7969885260326791331908) (lf 56628003266567)) (node (lf 1728595) (lf 8855364995867386429492) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 945860935041040404) (lf 16175194319) (lf 16175194319))) (node (node (lf 4899282953) (lf 3309933) (lf 111056043720716) (lf 4899282953)) (node (lf 64324987412501) (lf 9150512881256066826256) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 8043744292016778559552) (lf 5973401673) (lf 5973401673)) (node (lf 16712130803) (lf 107764957872170) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 98959536488483) (lf 945837291111841812) (lf 14161240211)) (node (lf 2072769) (lf 8265123215508996046876) (lf 2072769) (lf 2072769)) (node (lf 1826911) (lf 9150548944137946316878) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 1044943972181205062) (lf 1056863) (lf 1056863))) (node (node (lf 14832345243) (lf 927848738507571264) (lf 127550597431332) (lf 14832345243)) (node (lf 57729259970569) (lf 136353133035560) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1044909887320743944) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 127556167499880) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204359) (lf 3178833) (lf 972852292208951304) (lf 1204359)) (node (lf 7046766629) (lf 1080943082922639376) (lf 1098986069003436100) (lf 7046766629)) (node (lf 8929206034056095482002) (lf 9298023804341949300790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 105014500835364) (lf 16175194345) (lf 16175194345))) (node (node (lf 111061010333835) (lf 3375485) (lf 1099005860212703244) (lf 111061010333835)) (node (lf 855784546461073558) (lf 112160655343644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16644833497) (lf 123158993305672) (lf 16644833497) (lf 16644833497)) (node (lf 136905775554793) (lf 127550328922154) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 98966046916740) (lf 13690535971) (lf 1098959680724369428) (lf 98966046916740)) (node (lf 1581217) (lf 819754091852234792) (lf 1581217) (lf 1581217)) (node (lf 123709890961569) (lf 8855446079352376918102) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056383) (lf 111057922941002) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 117660831105096) (lf 972868784883367974) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 1080987063388209192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129454243913) (lf 105015306240012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359007) (lf 990866690986311688) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 1044909887589253128) (lf 2483200005)) (node (lf 1581231) (lf 819734301850910736) (lf 1044946171204337738) (lf 1581231)) (node (lf 7852499013) (lf 8855446061760190873654) (lf 7852499013) (lf 7852499013)) (node (lf 16846315699) (lf 6375997476) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 7748380189865518874644) (lf 11745239183)) (node (lf 532533) (lf 7084369465202851627036) (lf 532533) (lf 532533)) (node (lf 8191345281055680184474) (lf 1117012562409111624) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 891820484734795844) (lf 8389615675) (lf 8389615675))) (node (node (lf 188425) (lf 112163273687086) (lf 972875381952888868) (lf 188425)) (node (lf 112163408068740) (lf 981884780365135912) (lf 112163408068740) (lf 112163408068740)) (node (lf 106994141370981130044981282) (lf 118760074371160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 14966161488) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 138552156905596) (lf 111056043720746) (lf 1318945)) (node (lf 13758972100) (lf 9150666020136072118318) (lf 13758972100) (lf 13758972100)) (node (lf 136905372803303) (lf 118760074313740) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 9002677715489687502856) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 5369004044) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 981863889644355600) (lf 127550597431376) (lf 92487031319405306755432466)) (node (lf 119311441748119) (lf 1008911876090298432) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028069) (lf 134153237332004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170760) (lf 85766403588124) (lf 7748515297854340235284) (lf 87970662170760)) (node (lf 16845856947) (lf 1116978477548503068) (lf 16845856947) (lf 16845856947)) (node (lf 123709890977997) (lf 1080981572004216918) (lf 123709890977997) (lf 123709890977997)) (node (lf 70926889558125) (lf 107764958199876) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361555) (lf 1135014320561684532) (lf 972888576092618788) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 1008911876090232872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 882780300131205128) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 990910671653404760) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453062800) (lf 1008926176385433690) (lf 8560172053591711318066) (lf 1008911880453062800)) (node (lf 1071978770998018190) (lf 8855301945472603127860) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727060930661) (lf 122605478903828) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 747672310303211528) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3457353) (lf 9002893888271801679880) (lf 155655)) (node (lf 819750800901554310) (lf 8264843985735028801552) (lf 990899676335702084) (lf 819750800901554310)) (node (lf 7718264915) (lf 8855446060660679245876) (lf 7718264915) (lf 7718264915)) (node (lf 16040911055) (lf 972858889748545556) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174032212100) (lf 3457393) (lf 127550328799244) (lf 79174032212100)) (node (lf 64324987297813) (lf 8265123208911926280208) (lf 64324987297813) (lf 64324987297813)) (node (lf 729161) (lf 8855419045659984740416) (lf 729161) (lf 729161)) (node (lf 16577880279) (lf 111063492804650) (lf 16577880279) (lf 16577880279))) (node (node (lf 172051) (lf 100066497314856) (lf 81371108868116) (lf 172051)) (node (lf 1135012671697354908) (lf 8855446047466539712540) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 778319) (lf 9150566958536455831630) (lf 778319) (lf 778319)) (node (lf 974959) (lf 1098987168514957382) (lf 974959) (lf 974959))) (node (node (lf 14832345237) (lf 1008911880586788928) (lf 1044926379994726438) (lf 14832345237)) (node (lf 57730333745161) (lf 1008919572671741992) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 122604674187272) (lf 6912794663) (lf 6912794663)) (node (lf 3424531) (lf 1099005867393450088) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1098953083654373384) (lf 1597579)) (node (lf 58827831894059) (lf 783705504831881232) (lf 1044943972181082182) (lf 58827831894059)) (node (lf 5973368853) (lf 981884780365283382) (lf 5973368853) (lf 5973368853)) (node (lf 7852679251) (lf 105015306240036) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206973497100812292) (lf 3506557) (lf 891794094777729044) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 1116978477548240924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 963883575726948424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283609) (lf 882810542271004722) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 188435) (lf 117660831105064) (lf 91264834125860) (lf 188435)) (node (lf 565315) (lf 112162266054696) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 9150593986731289870426) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1958111) (lf 115455096930384) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 113263389466702) (lf 1098969576328790054) (lf 1564833)) (node (lf 113813212455051) (lf 1135039055815114792) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642341) (lf 122608700391436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 6124985639985762959368) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 882786895388639244) (lf 13221568645)) (node (lf 1581201) (lf 864770298124697616) (lf 972892974139195472) (lf 1581201)) (node (lf 12544308438262711205956) (lf 112162668871738) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8121131123) (lf 122609640030244) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892968591) (lf 864770297789153296) (lf 909808493555695636) (lf 13892968591)) (node (lf 991285) (lf 7600923335263932383260) (lf 991285) (lf 991285)) (node (lf 1810525) (lf 1135030259721961544) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 107758515519556) (lf 16980599027) (lf 16980599027))) (node (node (lf 729109) (lf 981891932828155950) (lf 107757508788260) (lf 729109)) (node (lf 47834058006599) (lf 1135007169977434152) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 134153237332063) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 972892974609006674) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 1008919577168183374) (lf 1098989367538040874) (lf 6509830173)) (node (lf 1695823) (lf 918834391621746740) (lf 1695823) (lf 1695823)) (node (lf 131957033582820) (lf 120952655151116) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 882780298319003656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 127550328438796) (lf 13355901063)) (node (lf 133603213615283) (lf 1134986279256653840) (lf 8560280157574954451026) (lf 133603213615283)) (node (lf 118211661586583) (lf 927853686309896256) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 860285396503117862) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 864776894657355804) (lf 882786898073387028) (lf 5570207763)) (node (lf 12953542837) (lf 981896879422521372) (lf 12953542837) (lf 12953542837)) (node (lf 121510733389981) (lf 1080983771027472474) (lf 121510733389981) (lf 121510733389981)) (node (lf 14020102025499227553884) (lf 1098986069003329604) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111115) (lf 927848737836482614) (lf 127550328799268) (lf 14698111115)) (node (lf 40136939708425) (lf 13690798120) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 118760074477656) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 1135026965952036954) (lf 9002920932959310135346) (lf 417827)) (node (lf 44535523123217) (lf 927840484519903284) (lf 44535523123217) (lf 44535523123217)) (node (lf 1639378441600868458) (lf 122605478952980) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440961) (lf 747672312182259720) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8117459179931387346952) (lf 548883)) (node (lf 8486322024707295297670) (lf 810727101253877776) (lf 7969939303522319876164) (lf 8486322024707295297670)) (node (lf 63228026183699) (lf 9298276004821570879540) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974385) (lf 1044940126843371540) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 3178869) (lf 1044950569250865164) (lf 1138699)) (node (lf 134702322573461) (lf 8855446040869469945872) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 9150593972437638709312) (lf 8120967257) (lf 8120967257)) (node (lf 16577650871) (lf 14965932074) (lf 16577650871) (lf 16577650871))) (node (node (lf 237589) (lf 105557411561507) (lf 8560235087493820203028) (lf 237589)) (node (lf 516151) (lf 837765192095219752) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 945866978798223434) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 1116998271643877440) (lf 882796791798988838) (lf 270351)) (node (lf 99135754527527676485877768) (lf 981902372551442472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 81370235961356) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 666607512983797768) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3277139) (lf 945830695786921992) (lf 1089541)) (node (lf 25841409253391) (lf 918833289694183440) (lf 8117513257211776352326) (lf 25841409253391)) (node (lf 7852417093) (lf 1080976072969682998) (lf 7852417093) (lf 7852417093)) (node (lf 7718199347) (lf 122608700391460) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 3408255) (lf 972858889278357524) (lf 1171471)) (node (lf 8120623157) (lf 918829991964557340) (lf 8120623157) (lf 8120623157)) (node (lf 121510733439131) (lf 1117005965339246664) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 972882534818578482) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838659603) (lf 136350381572136) (lf 91266713174052) (lf 5838659603)) (node (lf 1614019) (lf 1080962874132037672) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9298276025712291807322) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 122610042732624) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 119860458971226) (lf 9003056034351061729318) (lf 1564827)) (node (lf 8634058124478226456770) (lf 8264952088618760306734) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642281) (lf 111063492804620) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 7305577260705321746440) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3293533) (lf 945837291111350284) (lf 1543577607)) (node (lf 131954281660560) (lf 8043645186436697161744) (lf 1098993765584617552) (lf 131954281660560)) (node (lf 12544308438262711091220) (lf 1008918479200059450) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121131109) (lf 120959097602084) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143082815497) (lf 112163273441296) (lf 1098959680723828756) (lf 18143082815497)) (node (lf 991273) (lf 9150449837458353291292) (lf 991273) (lf 991273)) (node (lf 8389369947) (lf 963883583645859918) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 1004418178778546244) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 1116988376039227438) (lf 107759387836452) (lf 1946378259)) (node (lf 98531217821732469624815622) (lf 1008908577555300392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 860268901815189512) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 1044950569250971730) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 1135020368882270286) (lf 127550328799274) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 8264979113515059462196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 12818677772) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 972852292208590856) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541129293831) (lf 3178857) (lf 107756703268876) (lf 22541129293831)) (node (lf 8929061900174174208146) (lf 1008918476381487120) (lf 9003056058540317540434) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 1117004870659801152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 91264834330662) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 82814444134824463330082835) (lf 981891931620196380) (lf 7969885233938512265236) (lf 82814444134824463330082835)) (node (lf 12550840477) (lf 1135019266753396764) (lf 12550840477) (lf 12550840477)) (node (lf 139103322218653) (lf 1117015866581385312) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 1004413780866187334) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 1080971125167358006) (lf 1044950569250865188) (lf 15944730714125)) (node (lf 57730333745223) (lf 123151745351720) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 74773166686216) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1098997064119607384) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927599102173218) (lf 1135030262339436640) (lf 97863783284786) (lf 10773348927599102173218)) (node (lf 62128917192777) (lf 1116991671688036404) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211051) (lf 1004410478975811604) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 74772159741960) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 7748542312855034740744) (lf 1204357)) (node (lf 2751782921) (lf 79169669365776) (lf 972885278900027460) (lf 2751782921)) (node (lf 1089990970954113218) (lf 8043645207327418089526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577312605488510992464) (lf 81371108990996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885902347) (lf 3449251) (lf 1098997064119549964) (lf 2885902347)) (node (lf 3691405351) (lf 783712100156768284) (lf 3691405351) (lf 3691405351)) (node (lf 15034163414) (lf 9298276011418640646208) (lf 15034163414) (lf 15034163414)) (node (lf 8121131113) (lf 118753631862826) (lf 8121131113) (lf 8121131113))) (node (node (lf 99516339626117) (lf 4832165923) (lf 9002983966861419020308) (lf 99516339626117)) (node (lf 1564855) (lf 927837185984806952) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 8265123247394833252438) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105535) (lf 1004421477716131914) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 13690798115) (lf 9002893904764476096550) (lf 778267)) (node (lf 58829174300683) (lf 1008926169741606952) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781927) (lf 14965571596) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 891787497707765768) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 972852293551194120) (lf 4630585349)) (node (lf 11745419407) (lf 8264952072126085890064) (lf 9002983994349209714758) (lf 11745419407)) (node (lf 7852499033) (lf 8265069186607118663734) (lf 7852499033) (lf 7852499033)) (node (lf 16443662515) (lf 111057050353700) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 119859854393379) (lf 1098959680723779604) (lf 5301739535)) (node (lf 450601) (lf 8264952078723155656732) (lf 450601) (lf 450601)) (node (lf 120410684874907) (lf 1117010363385823304) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968664) (lf 1044932977064927282) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12282159239) (lf 819750800632234030) (lf 127550328487972) (lf 12282159239)) (node (lf 1613893) (lf 100060390408232) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 105013293342740) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 127550328922192) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 131955086876784) (lf 107757508788266) (lf 1826967)) (node (lf 8634058124478159274122) (lf 8855301942174068244526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820840) (lf 14965932044) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 7969660047360073564168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 81371108376588) (lf 4765048839)) (node (lf 63225878454323) (lf 9298023783451228373008) (lf 1098997064119550032) (lf 63225878454323)) (node (lf 103367511432038939215151126) (lf 112163071524928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389300) (lf 127550328922148) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035389081661512728584) (lf 1008895936393117712) (lf 7969795161945964691476) (lf 10035389081661512728584)) (node (lf 67623924949035) (lf 963856087936204828) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321693) (lf 1117005970976735310) (lf 6510321693) (lf 6510321693)) (node (lf 16846119099) (lf 1004423676336767044) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 864790088797028387) (lf 1044943972181000228) (lf 3959644179)) (node (lf 1035945575865442498) (lf 112163071459368) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990819) (lf 74773166325768) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 122609640243282) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 1080981571400237142) (lf 115455969345578) (lf 15100813469)) (node (lf 131405532684431) (lf 7600923348458071916596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 134148203995148) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 1098953083654012936) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4899020805) (lf 3342697) (lf 107757508788236) (lf 4899020805)) (node (lf 3557187605) (lf 7896134284241535614992) (lf 1099005860212736104) (lf 3557187605)) (node (lf 6510288983) (lf 8265069192104676802624) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 122606687453222) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1116999920441557020) (lf 909808493958610964) (lf 14161191059)) (node (lf 1581237) (lf 8855364982673246896156) (lf 1581237) (lf 1581237)) (node (lf 1135030266232520860) (lf 1135043459230433400) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 972886377539240006) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164980977407000588) (lf 1008908582051905594) (lf 1044953867785797668) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 113263388508200) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155989721284) (lf 972852292678778888) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244301) (lf 120953527591004) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1135039060579942512) (lf 9003056040948131495986) (lf 1368103)) (node (lf 12396716473473078771784) (lf 1080976072835465268) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7449927727) (lf 1004413777510744084) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 9002812823478508863496) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8117450172732132589576) (lf 286725)) (node (lf 88859811120685952419553314) (lf 702640711539064848) (lf 8560181070686570725444) (lf 88859811120685952419553314)) (node (lf 6107619411) (lf 8043744285419708792884) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 945837291984273428) (lf 16175194287) (lf 16175194287))) (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 115454224498700) (lf 79791760605864921497911300)) (node (lf 3557072917) (lf 9298086833846011674640) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 8265105220901695832128) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 107758515421226) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 98966985670696) (lf 972858889278717972) (lf 14161436819)) (node (lf 1482909) (lf 8855419025868775440412) (lf 1482909) (lf 1482909)) (node (lf 794719) (lf 9298122896727891165262) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 108864469827654) (lf 1007735) (lf 1007735))) (node (node (lf 10805813397) (lf 981890277923356707) (lf 1099005860212703268) (lf 10805813397)) (node (lf 57730333810761) (lf 138552156323880) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1044957718224109576) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 127550597431391) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335431) (lf 3211601) (lf 990866690986868744) (lf 1335431)) (node (lf 57727112224777) (lf 1116971880478474256) (lf 945864778902536262) (lf 57727112224777)) (node (lf 6241853523) (lf 112162400436278) (lf 6241853523) (lf 6241853523)) (node (lf 17248952553) (lf 122606686879780) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944059559947) (lf 3391869) (lf 747678904554389524) (lf 15944059559947)) (node (lf 1107989974220161190) (lf 927827290380107804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 131955086458952) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 14966161450) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 810733704834072708) (lf 13690757160) (lf 91262283989028) (lf 810733704834072708)) (node (lf 2105537) (lf 837768490630152232) (lf 2105537) (lf 2105537)) (node (lf 141302345474209) (lf 9150593984532266614870) (lf 141302345474209) (lf 141302345474209)) (node (lf 2023663) (lf 122609103372362) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 119857706909768) (lf 990883183661285414) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 1117015860944044072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243881) (lf 97862910623756) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 1044909887320064008) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 9003056017858387312648) (lf 4630683653)) (node (lf 1433745) (lf 7084387473004291375120) (lf 111057922818122) (lf 1433745)) (node (lf 6241689621) (lf 864793387868880954) (lf 6241689621) (lf 6241689621)) (node (lf 16309182643) (lf 14965932068) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 8560036929110215540756) (lf 13892722831)) (node (lf 8120705077) (lf 7084387479601361141788) (lf 8120705077) (lf 8120705077)) (node (lf 9224371956933029675162) (lf 1135026961187029064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 1004411581708681284) (lf 8255332411) (lf 8255332411))) (node (node (lf 270357) (lf 927848737299611694) (lf 1044932977064558628) (lf 270357)) (node (lf 125357547602052) (lf 1008906378532012072) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 122610311200831) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 134148203995216) (lf 17249050873) (lf 17249050873))) (node (node (lf 270365) (lf 963883580894396494) (lf 972888576092618794) (lf 270365)) (node (lf 14765629642) (lf 6863008549512073887796) (lf 14765629642) (lf 14765629642)) (node (lf 136905372803301) (lf 118753631862796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 747672307484622856) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 115454224138252) (lf 11208351879)) (node (lf 102816619602099) (lf 1008885487811231760) (lf 1099005860212703312) (lf 102816619602099)) (node (lf 135804250415303) (lf 1080969471201968192) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028021) (lf 134148203995172) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 107212853018652) (lf 7969876226739257507860) (lf 1204243)) (node (lf 16845856923) (lf 1134992876326420508) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218715) (lf 1117010369023246422) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 107759388057668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 115454224498724) (lf 10537361547)) (node (lf 44535120453701) (lf 1080969471201902632) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 1004410478170505224) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1004423677678944344) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 1080983764853276707) (lf 9002893911361545863218) (lf 303139)) (node (lf 8781650092016033906830) (lf 9150449850652492824628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 860278798225293332) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3539273) (lf 891787498379329544) (lf 548871)) (node (lf 1035927981531652258) (lf 8855139796094808195088) (lf 1044942872669454404) (lf 1035927981531652258)) (node (lf 6107586579) (lf 9298167918430513791028) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 1004421474092253204) (lf 16040911023) (lf 16040911023))) (node (node (lf 9195012228) (lf 3482023) (lf 7248412684) (lf 9195012228)) (node (lf 11363716796102272647188) (lf 8855419019271705673744) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 991321) (lf 9150566950839874437184) (lf 991321) (lf 991321)) (node (lf 16577880247) (lf 122609103093802) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 107214597963816) (lf 1098959680724140052) (lf 29139004465171)) (node (lf 1564735) (lf 9298167905236374257692) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 9298140911126400680014) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 1099000917913403462) (lf 974943) (lf 974943))) (node (node (lf 990879889489084564) (lf 1008913531800387648) (lf 801731998506172454) (lf 990879889489084564)) (node (lf 99135164195684672269221896) (lf 1080977167783411752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1098953083654496264) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 134153237332076) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3342673) (lf 7969939270536971042824) (lf 1335443)) (node (lf 10994736874783047434250) (lf 6862999522521609830416) (lf 108858899562566) (lf 10994736874783047434250)) (node (lf 6241804357) (lf 1008906378532159542) (lf 6241804357) (lf 6241804357)) (node (lf 7852679219) (lf 122607492284452) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930122) (lf 3539325) (lf 909808493555646484) (lf 1206980094371930122)) (node (lf 4362526773) (lf 1134992876326158364) (lf 4362526773) (lf 4362526773)) (node (lf 104576584825608357357895706) (lf 981897974504865864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 882803389875388466) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 188423) (lf 119859854393384) (lf 972868784883023908) (lf 188423)) (node (lf 581699) (lf 963869282075574312) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 9298167939321234718810) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958079) (lf 122609640030288) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 117661435715670) (lf 9002956955159259398182) (lf 1826977)) (node (lf 129207314784459) (lf 1135043453861691432) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454227497) (lf 108864469516300) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 666607514460258312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 891794094777597964) (lf 13221666949)) (node (lf 1974465) (lf 918839886764048400) (lf 990907372917112912) (lf 1974465)) (node (lf 12544200349672228290580) (lf 1008908577555415098) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8389566579) (lf 118760074313764) (lf 8389566579) (lf 8389566579))) (node (node (lf 7600842263877932630150) (lf 878307490117713936) (lf 81369229508628) (lf 7600842263877932630150)) (node (lf 532521) (lf 8043645193033766928412) (lf 532521) (lf 532521)) (node (lf 6510321755) (lf 1117024657037197384) (lf 6510321755) (lf 6510321755)) (node (lf 16980599019) (lf 122608700489796) (lf 16980599019) (lf 16980599019))) (node (node (lf 729097) (lf 1008913530592428078) (lf 945863679390810148) (lf 729097)) (node (lf 98531217821735768226848834) (lf 864793387331960872) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 105012487356424) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1004421478253002834) (lf 17249018081) (lf 17249018081))) (node (node (lf 270353) (lf 1008919579315667022) (lf 115454224498730) (lf 270353)) (node (lf 44535523139655) (lf 8264961099116549947444) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355080093924) (lf 122610311200780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195187) (lf 891787497707962376) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 7248052236) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 927853683088670736) (lf 990907373990936658) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 963882483328925760) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 882796792805621798) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422740499) (lf 112163273539612) (lf 9002893894868871446548) (lf 3422740499)) (node (lf 1581243) (lf 1008918477186793500) (lf 1581243) (lf 1581243)) (node (lf 139103053766813) (lf 1117012568046501978) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 1099000917779185732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 7248412708) (lf 14698373275)) (node (lf 48933703852103) (lf 113254932742184) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 909801897895477256) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 118754504335448) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 1080987066810892384) (lf 945853783786258482) (lf 1368227)) (node (lf 62128917192783) (lf 981883680853655604) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639378441399517284) (lf 1004400583371014164) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473729) (lf 9002758780282980319240) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 8560181037701221892104) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 819734300642836496) (lf 8560235113882099269700) (lf 2751782949)) (node (lf 102158438020456222074355730) (lf 864791188845625398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 1044916484390510612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812045835) (lf 3277173) (lf 115455969345548) (lf 1812045835)) (node (lf 16443154581) (lf 9150593946049359642640) (lf 16443154581) (lf 16443154581)) (node (lf 8120901705) (lf 9298167925027583557696) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 115461539381290) (lf 2039929) (lf 2039929))) (node (node (lf 172037) (lf 105564055535656) (lf 945837292856688660) (lf 172037)) (node (lf 516143) (lf 864786790262095912) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 9150666037728258162766) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 1004418179181199434) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1116998268757762112) (lf 7748515307749944885286) (lf 778273)) (node (lf 99135754527527676485861384) (lf 1008923970718318632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 122605478772748) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 74769206706184) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3342675) (lf 9002956938666584981512) (lf 872488965)) (node (lf 61026049810471) (lf 7600869285471334072336) (lf 8560235114981610897478) (lf 61026049810471)) (node (lf 5570600981) (lf 1117004869988712502) (lf 5570600981) (lf 5570600981)) (node (lf 16577896691) (lf 108864469516324) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 3506559) (lf 990873288056274964) (lf 1140973579)) (node (lf 4362526761) (lf 7084360458003596869660) (lf 4362526761) (lf 4362526761)) (node (lf 138003542139083) (lf 1135020364117164104) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284696) (lf 972875382422962226) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838921751) (lf 136352529055784) (lf 1098969576328445988) (lf 5838921751)) (node (lf 1630403) (lf 1116991671687872552) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 9150666047623862812768) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 120959097602128) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 119860459233370) (lf 909824986230177834) (lf 1826971)) (node (lf 8043708269824413548682) (lf 9150395804158429397038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 111057050353676) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 7453151213295266594824) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3342685) (lf 972858889278226444) (lf 2617319431)) (node (lf 1466419) (lf 8265006115321614434320) (lf 990910671452045392) (lf 1466419)) (node (lf 1761367) (lf 1117004870257147962) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 120952655151140) (lf 8121131061) (lf 8121131061))) (node (node (lf 44531361882121) (lf 927848735286345744) (lf 7231925398996240449556) (lf 44531361882121)) (node (lf 11511308769138041061416) (lf 9298023790048298139676) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 6241869853) (lf 981897982155374670) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 972885278027612228) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 1135002774548742190) (lf 1098986069003108388) (lf 1946378251)) (node (lf 98531217821735768159698950) (lf 1080966172666970152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 666607518017028104) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 1044957723190165586) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830161) (lf 981902379597906006) (lf 7248412714) (lf 6509830161)) (node (lf 131405532717255) (lf 8855274923874838855732) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742795) (lf 7248535564) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 990866690986508296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 111055640805388) (lf 40133315338247)) (node (lf 8929061901273685835922) (lf 1080976070419546128) (lf 1098993765584830546) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 1135019269169315904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1004421475300212774) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 8560181044298291658772) (lf 10134659219)) (node (lf 1532061) (lf 7896134290838605381660) (lf 1532061) (lf 1532061)) (node (lf 139103053652125) (lf 1135030265090900064) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050869) (lf 108858027147334) (lf 17249050869) (lf 17249050869))) (node (node (lf 51129237020685) (lf 1116992774085738550) (lf 115455969345572) (lf 51129237020685)) (node (lf 48933166964745) (lf 131948912115752) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 122604673957896) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1099000919121363032) (lf 3326217) (lf 3326217))) (node (node (lf 10773348921001831055364) (lf 1135030264486920288) (lf 1098976173398556722) (lf 10773348921001831055364)) (node (lf 53331750363153) (lf 1135006070465953844) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211047) (lf 891794096455729172) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 945830694041763848) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 7969903241739952013320) (lf 1335429)) (node (lf 7046766631) (lf 112159850037264) (lf 9002983993249698086980) (lf 7046766631)) (node (lf 981902380672499858) (lf 8265006136212335362102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242064) (lf 122605479493652) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033517067) (lf 3506553) (lf 1044956066809085964) (lf 5033517067)) (node (lf 65424633258023) (lf 810733698323644444) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007638) (lf 113263388508232) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121131097) (lf 120959097602090) (lf 8121131097) (lf 8121131097))) (node (node (lf 810733704834072708) (lf 10939334696) (lf 990873289130475540) (lf 810733704834072708)) (node (lf 1564847) (lf 981880382318559272) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 8855419057754612645974) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1004423676739420234) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 13691543624) (lf 891803991053746214) (lf 188431)) (node (lf 12175328519692063694914) (lf 1080983764853276712) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15503777959) (lf 105014500835340) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 74772159496200) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 9002983960264349253640) (lf 1409392645)) (node (lf 16040452263) (lf 8855247882485865283600) (lf 9003056051943247773766) (lf 16040452263)) (node (lf 7852466245) (lf 8855364996966898057270) (lf 7852466245) (lf 7852466245)) (node (lf 16577880275) (lf 122609103093796) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 702640711203520528) (lf 6567788569145960087572) (lf 5301985295)) (node (lf 8120623145) (lf 8855247889082935050268) (lf 8120623145) (lf 8120623145)) (node (lf 138003407855771) (lf 1135024762163740744) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 97863783407666) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 882803388063301668) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 112162400288808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942187) (lf 105015306608690) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 7248412735) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 131955087138928) (lf 909835981346619434) (lf 1564815)) (node (lf 121509793849541) (lf 9150449847353957941294) (lf 121509793849541) (lf 121509793849541)) (node (lf 108807456308923179341512744) (lf 115461539381260) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 8117233999950018412552) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1098959680723648524) (lf 9597689991)) (node (lf 92484965266054652776169490) (lf 112159850299408) (lf 1044956066809086032) (lf 92484965266054652776169490)) (node (lf 103367511432038939215052822) (lf 927847081589669952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 12818677796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389081661512712200) (lf 1116982327450206224) (lf 8560090972305744085012) (lf 10035389081661512712200)) (node (lf 11585104751532957909018) (lf 981870486714122268) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 1135020369486250062) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 1044942878508122180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127827) (lf 864790088998453300) (lf 1098987168514752548) (lf 6107127827)) (node (lf 963883583311200390) (lf 927847081589604392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8929278100447367282850) (lf 122604673597448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 1098993765584724050) (lf 3195139) (lf 3195139))) (node (node (lf 12953329809) (lf 1117010368419266646) (lf 1044956066809085994) (lf 12953329809)) (node (lf 1071978770998051014) (lf 7896071253637961613364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846250187) (lf 134155384815628) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 747672307753074696) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751602697) (lf 3178861) (lf 945863679390810124) (lf 2751602697)) (node (lf 7852171315) (lf 8043708236831480463376) (lf 7852171315) (lf 7852171315)) (node (lf 729175) (lf 8855365002464456196160) (lf 729175) (lf 729175)) (node (lf 7986896983) (lf 1098983323579875366) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 8560199058696801173524) (lf 12013723795)) (node (lf 12953493661) (lf 9150512887853136592924) (lf 12953493661) (lf 12953493661)) (node (lf 9298167940976811278492) (lf 8043744299713359953998) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056891) (lf 1004421477447696454) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875768844) (lf 107215269199936) (lf 1098997064119549988) (lf 10478164982626875768844)) (node (lf 44535120437257) (lf 117661435084840) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1004421473286946824) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 122610311331932) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 1135043458626453624) (lf 1098976173398786098) (lf 30239724216359)) (node (lf 12396644407632502259728) (lf 1135019268364009524) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449731119) (lf 105013293219860) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 7305793433487435923464) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbae18d82ea842707bc109420f83de083a10ac1ef042909be0f8826e84e707c413944258676109220fc33b083d08360f7820c86c70cdc1b144798a2611e223bc51308ed11d62898474854b0c7415242a9863a0aa213bc1f104ed09c60f8827084eb07c413a4361866e0d821aec33706b90d7e19b835e87730ce41dc43bb86720eea211c33b084511c6289847088e7144c239452f8a1e14ba265c5110995131e28884c6898b144426244c98a221322944c339251114b6287852c8a57143c29545318a1e14c21b2c33706c94d8619d9360a597144c96552fb83e24bea969c31d25a54e3e02792a0a71b0634049538b90be1e4644e8790a35f136c61150c5a18a46ba90ac59d0b2a1ad2120c7310482070a1b2c06f0b3e0d928cbc55500520842888c7450912137408a937b261e4e22873d0e70856110c21f90e4a1cf444421c843521cd4446888844b2429305e60b82cf05722cf260bcc17057a2d6a210c33b084143169c590c50896465a9c5c439086a43029c4c1cb270f05640bc5217889610e490b41938e7a142c9c08407108a211c45988a910b620fc99c819308b94e1639e848709ba4dec9c1c1cd10ce05e43d1c7f50f45308e0ec8c22a703058c3658407095914862838520868f01341a3537f8b2a173a9bec6030c02157a44dc89d11354dee28381cd09ba14729bcc2d505a60b0459d537785aa0b4c48d53759236308c498521f80c6012c0445219a1de487c2169218a6e71c5c38f86fc8843191c21051afa19246bc21b919c9333388c7b084371ddd10860838420926f24dc16789989847141c3a2851d26060c8a3e3c5d90132151411788730fce1f1a1a4c3bf06912d2e61182cf05722d2a611cb69057a308a9b8c0fd08454dbe010802901114db69af9362a6d7012c0909369804a02229b2d3651cb14d9e289850f093d4d9672684271ca54d8e0318212a6c31444289841ca6bf16742cc873084c707b4131535d867603f4210535b867610823bac8590ee94d6649582cf13094d5e1678982a6ab012c047488b83de165410747c98c42222c3e45353817608ea14fc58b0c620a7c2a2820b0eda21ca9a8d34b269d183e2b385c08c17183c305855ea69f07ac04c82308a671d4c299534d8bb207ac04c932d04624d2e3df877897a34a2c9a58bc905a62f429a5c2b905822f9a9a4c71f0e2a1aea9a3c7350dd54d160f5809f04611ff642c87fca687189c3128730a6831bec3375043a062410c21a9006a67f4cfc2248433206d4cfe818843920854cf62a885530dbd4a362cf928ca677046c0bc5339890e14721f1c50f018e0f8a99bc7570a614cd62fd8317017608e2999c5070e820fec28f5331865a15b419f532f81ae29d2996c09925c94cae2b785d903d602640fd822f0f7e1eaa994c6cf0e8e1cc2993c3370a2a144c1b253238eae4c8a992c09f045d1f3645087cca647143c0f18532a643031c072531f84460874895531da63a15cc2b79224a63b45542b59156a6374c6c908857124d14c6e2b5856d24254c660838424a62f1af43fc5315807a0cfa989c8b30f914c460d681bf01c94c3e42e930d91521e6a985c62111162072367c6cf0d9a157a984c5dd0c2508460f78210a51b07bc94653078bf61882982c5fb03fe08ea95fc515019a4afa981c7f110c7219443153018d96058c16f52ff86361b6c3008730a5fb144418d86dd0e614bee323810704e54be631b855f0d0e19c296fc54525be17ba97bc2cf057a306297ac56903f14bce10c92f183ee1dc604387ad0d7b228c3b846b98d7a1c5c35c52ef8a7617aa200c38b08014bb644187aea5d71b4437e440181ae186c20052e9844e07da973c6e70bdd4b9601b80d701594b8e3ae87f6a5c3151496fc87f114221a20fac1e703e907ee0f3804103f54b7630d92db8bae17aa96cc5d90bd54b5e3fd88839132220a96ac87f0bd54b4e34a814105514b460f381fa9023204445087f6a59f008c00d808ca59b15cc14681faa5971a540a08474a59320444508778a58f1a943558730825305dc05941238da2131a049c129003a048a048c09300320242962c50f0a6517c635485ed8d621cc229bc5f10a6e17b2961d2b3023d4b062eb85eea57b14ec2df4007800e001495e52b381f203dc0e147b78b824acc3db52bf8c220f8a956c5150c220f9a1a2c33506890026004800325594af631782628f7b14541f1476d8eda1ef2403c859100d4aee2f586150b99222e459888aa57322844084801866a0d223aec75d10014ade07d8124a56b2004959c8a110e94a8619a92a08f7f22843df52b19006204a41ac0070006176411747658eca20d2957c009000221de2c183528ec31d8443b47d18eca1f42401c76110054ab62eb83a28f9f0cd41a347b98f72228c3e752ab8ed21f12954c5ef254f2044450887ea54b1cd431052a391461ee2950c57b06914a7e01d803720c9206607d81268ed31da440c529d91421eda3e0c8990f814a6e07e8126a53321843c3c88f0f0d4a5e0ed818ea52b04ec09f8032a52704f409c8032a5231b440b484c6a51f02ec06e528d80de084a33ac51107520f8a191c311064519be33a854b0cdd4a2e16682c50566308a944c16702d20eea0fbc1e703ed4a1e65283fb14bd4a161fa83eb19b14a0e214843b22254a0693f9281006e00ec8255281a4fe3eac0208f94a4ff00e401f80451f2d) (ReplayFast.packedGroup 6 0x6cc26448698ec221a2a2cc0ad28af1e043ff53e58462015c3e2c7670f89043e08793e4a8ab20543b154538b8251463b087f8a89f07749ff544d80ca4d52a25c04b0249512602593150065511e0268344982b1b4460a54458096510e9598124a88315242ac8670a81350241e9543fa0523f4410d8fe4a87b15dc338543b89e214c2a1cc84710b950de0ee84f327fd50d60e7943380fe0372a18c32302f650be3d087f0a85b02f406d542b8c2a095227ac74b09e905960b28167006550a631d935ca84f16dc041939ca84b17bca11c781110d5086a029332a83f1a34398541d8bfe0f4aa0dc6410e6150662ff8238a82f1704a0ac7610f59504e31787a8a8231da43d2540f808602c2a06c0650115502e0ac817aa8134e8c06d540789be1cdc28f540590c222343c3885b262602ec2fd9403a60e227411080dca803056436282e0a7ff1d4c29853fd8af61f3a9fdc73906461bb49fcc8890fd54fde04080dca7eb1b449f9c16918294ede0ec93b6a7534ea430f53f18e9613c49d647858f221e129f7c7b50ffd4fb694c8520a7d74a4c15553e9817e0f529f3c6dd09954f960aa81788d031b140ac831309be1cdc0e6850710b621743ef930d11120b8416f817902f61bb437588b70132176431780eb0bd621fc3df87cd0f5208bc13186810bfa21b29f1c3fb276d4ed62fc93b4a7c302f41ea83790c414f7e42287988f471e8c45753dd8912308a9edc163095d4f662ca93d780c608429eac3a909894e669cc851ea7a7181c31453d18b2a08429e7c73906454eae9d58150a79b05a426453cb8bf20f4a9e4c33d07954f1e2cf8362a78b06cc072533982b6136436184ae982b0ea42644bf58ade2f9e9c98b37a5da17ba520cb3717ce0c1499c830314812ede1d492be95830774279853094832b0499c8c15166e093452081c9176e2fd29e1c16f0dba1322381c11502f1188e0a88797109d187631187030c394f060e593bf8e860c8a9d3c4e90a6113d627a93a6a77b1d1419153bba61e05ea9dcc7eb06454ede3a283232606147a9dac0bd07a54ece3c380dca76315dc2e753af911a1882449c7f311254eb60f08530a7574c343c753a9982214829d3c1dd0a614e960ad86c325e7101c2564c1190c622425dbc083048a093c5db8c1101761cd42db83f9260e4bcc06e53a3903a1e0a5f3c2cf17cd4e861268090a73f16549b1539d81ba4bcc310539b8d8612b29ccc6ed272f222442e5381a6664dde94c80dca6db07749625339a6722f9a9a9c3cb078a0ea427e5339859e2cda99bc86d10b54c963b5885aa62b017c03081c2a5eb069443752f38f16224a973c60507c94b363028628a51f02f406e52198e6e137c28e4b4b9f5610e47ee47e58fca219a49bc7df05bd22e6083864704e922de375856b0dd9090618f82408f8f07ac3e341938cf6064a14fc1e9053d22d60f7936c916700ec97948b1a1ce4862454c73d267104a601f8128914f15ac97348a38a124e02450d377126d0d2619c8348913b0c5c9a94899a6f22d2a44bc50f266d223e196931490ef176c9924865865e21da42cc045259921360f392f484bf07b412f41f383ce07ca11cc317047108c60f58230845f07ac11743a786620e9a3fac1d5251d147e283851e869f0cbc1a74355865e0d52105c1e90415081e0f48206841307a4104423b862e08ea1d1c331074507e60f381f884cb07b4132426183da098219fc32d067d0d46197835086a70cbc1a94357865e0d5a20bc333082d12be28484ae87a714341e944ab8a1212aa3c6c7f50f191fce3fa87f28fcb1fd43f247978fea1e5a3c5c7f50f15069643281a48f4321943d0482390ca208a3f3c86510991e2643287888f2b21943ca40178fce005a3dac7e70f691e063f387808eef1f9c3bb47d58fce1f523b3c8590ecd215642c8854905b2164416477f90b21dfa446c88f111920864478820901b223c40640f5913a03d241dc89d10751f5e44e87d690832274420480b913a202a444c8a9114d211e4548846907322a441c47e191521f82436c8b310d91dae459876a908b22cc422483d916620f240ec8b310391f7e45987de90e7222444b48539112214a3eec8890fb920a644c8828902b226440a477d91321df2413c8a3104d1f6e45187da8f5322843d4475b91421d6a418c8a110611c4e45c871290e322d4389486f916e1c4a436c8b10e251516437854490d721b42a2486990d615123d4c8690a891e9e43985448f4b21c42a241a58f4e06923c6c7a903491dae3d281a481eb1e3407a40178ed6005a3b3c767002d1d8e3b180168ebf1d7c00b475b8eb6005a3cdc1cd0a0e147c42e88a90f3605640bc88a70d8a1bac42d88b30fbe0a1416f5395809e200216fc31305bd0b8618982e0895b1424256445d8a16117222dc50b08b5117e285845e87a314341e843d58a1a0f521d0c33107410e9619883a4873f0cc41cf451d8a0e147228cc5070a31146e283851aa50711049414347866a0d1a091c511024514ce2878532a6c707bc9b1537186764dc2999c1d726654d162ed9344a633191c98c53938ade07ea980c31326014e462bc87cea52313bc9484243863e090a1f3c51507cd130e28884c286870cd41a143bd86720ef21dbc339076d0ed619c83b487c314541f043df8a2a0f7a1f2c51507c90a9e18e82a685570c7415542ad863a0ab220ec33b0839)) (q (ReplayFast.packedGroup 6 0xde42e0556f8716186c2df556d8d2e1282ab5d2e52215523e34a948ea553026c2eb92a907453e6e020803b1f35559e6d2827b2ace372c2ba8049176210bc6df863b08763714a678daf053a085c2c6805d03f24a8e10592a30f59559e14b831b06320634ab3555f8c76368e25893708a7315d402492d0845708ac6d445358ae618bc0fc82630f9a1eaa103cda30f5607e429c853504c61ee41034da3a53a1f34aaf422b9b3255646d28d930456368aab4d3cf0ed61fa2115c0eb050215d40248437088e11042258dbf1b9637146ed863b17620a7410b81f90f564a743e692b904c6097c29f853d040e082c115805300ba36bc230835f083a0f3425384b1074e36d2a18c1cb2861559e37d830caa07540c43755658bb217baab1c7d50f4d1db63b687feaac311841b1555f840e14f41314895912a1972104d29d0411556e18d831d2ab555762a9854b0b9d556e31e829304e15566aab8d931b5239fc21b8dbeaaaf0c6c18e829128e1555612885ccaaa70c7c18c8254914f1764453555189520e92aa7c385067d3cde79b94daaa9b0e2c2c180590b7e021c1f98352aa9707d4aa4d2ed0bd54ac62c1861b2561551e1c592e501ae002c04352b186e216fa957c09b07451f2604c87ab0f661ebc3df877f110608bc05692e50bd617bc2fd87350f922272004c3cf00124ac495755458b0616faa85c8850efe52da5d8cbb12a1652ec397871d2a870c7c18c93110c520952aa0c20f0a8e0834a9fc0190f9d54f618f831926220952a9dc63b26b54b0637392c0aa73012401e8d5aaa6f1abc2e4553581d603b47168e7f1c9154ce04c8e84aa630a240fc4edf9dbe15a42b38e309dbf3b7c2ba8e5aaa5f0e14447552d831a0482a95c7610b7954a6079875aaa4f546443d552589621072a61d4c31649534602494d103f15476024951caa470064a90c0250249547ea0a85bca9a31eb43b094d0aa3b07e4a8dc7b32a331ff419f551786360c7477594df1d5954562ec8ea2aa27049c1858672a96f02640565409a96e0cfa432c58306f201643d587b30f5a1d743ba876110ca021c2df81cf017a185ca04551180760a0c426486990d21702a87d4150b7d54362ec87a8aa1753f45d85509863a0c6444c5507803a200279bcf3702ee37faa82c569282e2132a81c50d017e0692a80c8030ebd53fe2cf806f042953f618e831f111553ee3d587b30f5e4ae43bf8883074602b41f985eaa9f34f3ca178178a9ef026ca7ac7b30efe02c2a79c583069d53c630d85eaa9df035c04354e988c2531e03283629cd7027c2ed83a49c4b026c9724de7813602c26cfc7b110e619725d8ce25298e379c7128bb104f2011496887b30efe367ca7494db1cd553b631d866ca9d304546f354e78af20d0a73fc31b063a39ee083864704ed39b602688009bcf367c6f38bb11cf6539c71282971cfe15cc1488e6d04f24e4ca7487af0dce220c2f58e6b27261ecc3bf87ab0f7e0104995934f0132536c16d85fb015a072444e81790f421f2aa75c04f272153a6a738e25176209e45f354e78bb239aaa72c8830bd1538e0f994e18f661dfc05654df8c7a09c2a6ed4230161536e04c80b0a9b317649a754d78efa1ebaa6ac53b0b79534e1bc858300b20d52a68c36b0b06183aa67c46126b9533623094c98b260d8aa5fc04b297b03f40924bc78af60d1a5d8c31d063252fc5d88e6d297a2f241678b249763389413d831d297e0c7c5d8831b178e3894a648d9f1cf639ac0209393045a08ac3d987af0efe220c18d83190bde532e05886e102e60c32a64ce25298f15bc73d542b81a250aaa5fd4bf0632530aa62c579068d530e15e94c185722ca2a5fd4bd1cda09ec71254bd86360c7413894710c7a379c73f828d1c4952ee18e831f2973018c1064a698bf6187a533c3130d8a21b2530ca6914c232c41f98a6694c30fec1f78a6094d329a465983f1199152de9f781f6a96b52d41fb83e914f952d654583ed1a01506e322941aa9671b1437654b1808a07caa57c753275952b62fd83f90c4152ae0f08532a95306c4265541d817e5072a53c19b01b90f4e0eb80bd07a61482a52c3810c1d4e5e39b9396a9471d3c35b549d8e9e5272a1dc74b287552860ac86c505bd225e0f18896a93f1cdc268851ea93b0774297549b83c24b12a4cc745292d50b60eb83f12859525e0eb83f70a4152563da87a6a9274a4c019826905515246446879ea7774eec28e548f828211e2080c1050202070aa46c5b707292a16959804b024129ae5358a85199e0fcc65a4a8587da0fe468b4a6b95362a141f58a6aa91705a41d784c8a7bb136c9ee54898c2203341f25487830e4acaa42c04f0249520e17094818fc21faaa3fccf928fe33d2a29d453067d4ef60ec93bca7b71b2c9ed53f589d64fd2a3fc3f5195151f653c8cf507f633e22e9c15b09ae4cea2e8c5d10a8e174aa01c5fb01761e643cf93130f0e2234a01542183920fec3a084dd284151ee94c80daa64b141c2418133264a1482a3cc057041551de08981c702f151d6a318178a8e704e415243d387a620864108860a8db136c0e9946ca8e303ec137546f828211daa36c489272f14749cb86eaa7331cdc9cc546b86760ce426254698752519e38a8719099251960d987bca8c71e843f154618f461baa3cdc4df0f35517e18987df0ed60b7c0958257055151760ad84aca8b7) (ReplayFast.packedGroup 6 0x3ba2881d3c51da939de28985151cee0d9477f4fcb80963dee031808e95db144c28a8e8106ca3c3a4d9c0fb04e916961e393c51ea6361c396871b0a2614447bf8f3b0c52186c676840719c912a673c83651e0510266c38f7b1f96440c2548edd0786010c6c392e11ea6026c396871b0a263dfc20484070b4a18a467245a58c363cea204c5d70ace0cc42898511136633841d2840925721da43fb887f0f4a0cfc2d285ea8953440c04d92e1078612a42b38043085e3cbc1be833f0ffe1e04058850f0a22135c26e8cea89534b8428785111daa12a467584db09ba33c41858aeca2074b8478b8f1f085e3b2a7e5c3c7271d3dee9708e131bfa3dae7048e1f0ac6175c7e5881b0f6a37940208f57844a07da771c56903f5386631e80fb052a09d26c3cf6b22063b8c2bd8d871ef63d5c70c9501809e1f3a7abcf6b25c210cc7ab4d879ed6143c28886fb09fa063470c91031dc63dac5e381491b0d440e7b592e11eae143c2889501085e38647bd86fb2205546ea8d92d0ab17143c289849c9f1b144c288841f26c200942a993269ed73e3428785132b1638642218f6aab173e342878513278a3d5c2158f6b893a3daaac4c5130a22145453e840714fd561e28985150c65561600e841eab0718f413a557d877e55f2ac0c6fb09f955fe37084fcaafb144428a83b7076a006c2a48800a243144c2889120aaf7144c288851506ba0d7c2a88023077955ae1858092aaa318f43395419817e5062aa6c1cd2a8f53bc28f54b58a1e145428994b514c632ec1f88cacaa03112c21b8f8d25c23d5a3b9c77d0ee553ee3a083fb266653be6088620a9ab1df43b153afa75e1fba9fcd3f90dd54f1e2148dc3278b144c28892baa5c318ec9b052bb81fa107a93ec697093d448619d9318a207063427e4db3851a07e26d0cdb306ca3682319c06506bd099631986c504c9440603793c6a1ff1d3435d50bb834e4f12810c74f27593f2e04d95508fc321c43f082de9f633ec414182851f553ec67d8828d1f953ebe0268035080a42947d790bb1fba4cfc1df902d209240842b790f9050e4e4a87cc09b0bae53ea869c59306c142ee21c8fafa14a0ca4026804f00320ccc7d58fc503ce15cc3168faf1f8242ec1df8fb91f863edc2eb90d321ee55d41e683cf06c23ed287bd2b910fe4aea869c5d70afe164c4358fb5102a0f3caba50bb809e01347e284311f7d3ebe026804f1f8601340278fc5009a013c7d5862d0ae6079c1998fb91f5e15cc29d94f1110e1ed4857c289272542961948342a0bb1d34359905b8e4e18a27d7d0510bb23eba828d2e129e1413e36884c29f53079c42c4b4b8ac64ac4200d41503ed0ca6026804f006a006c00c85470ac215242bd83410af20ca421c8401209e41245a58fa9050e4e4c3d7888320a214fca78902ca0a34e4c3d687610f5e220c3d5883101da40b496e902107760ee4253841708ae0d8c80c94892562086c1088feea09f006400d803502920ca24cec0d7016510062a3927d230e429482382870801103e04d80ac88034e4c3d581e701da00d41998401236a015c3ad809923c1100600c821104664cac8f043298a92151c1949121224642e47e0905b05124e4c3d587b30eea1dfc20090ff0776129c2078219218e0844119932b21a1103e82d88310c5a151c207910a90cb12946c9874d0e61103e06b92e500160044043841706e6115c1b190f68803026cab543298a8e0ca47e18fab1f8a3e5414493930f5e1eb44418761081e100430d8fb8881f086c7d6821104664cac7d744018ac214dc2f5865129a90ca62a485610a8e2194207899d065242f48818227077207dc1e687b3105a100488743298a9215842a38329215e0eec1dc84a704520f34316854720ba413c43f9051110941761e6887510f641463ae88310efe0d4c856836308ae42c420b801125c9413e2b090b10716186c29b86510b850ca611381f70f661dd43bf83292a8e43f26ffc16909950ca611381f70f661dfc3d588310eba18b41dd83b9094e0f341a9832900160034972841708ae0d8c8784329844e07dc3d5875d079a0d4c25387b30eea20c43168329082e115c1b190f1071653ba194c22703ee1eac3ae83cd06a61ecc3bf843108560044972832921e1364e252868909390ca611381f70f661dfc972851106c60f641eb8dff2212441c25c84b708d2119c0e187310a4a364c0688329209e062c281504f8a4a13bc0f24d93815605cc28187470949267689290bb220218b411392e907760ee43d587b3094e0f343ae88310eea0d4c87c836308ae443420b838b01ae0034043440f881e449485d899d0bb6434a4ced2e90f564ae40f3862d01360ccc3d4858321f20d841e683a2881f364c20792b910fe4b74858440f8bae026c1999575074a0f34203840f06c242b42c1837900b20d544ce95009b27175c04d822703ee1eac3d987af25721dfc44183a525ca02c42f784a709aa05cc3708501221121962a485610a8e0ccc82e904b20be079c113862d085655ec21890570f561ecc3d787ad20b21d743ba88830ec2364c82785832a9a1ea42eb88649b27089c6cb8d9306c20d8c234957d20a20eec25c83d90386414c292838b0c36170c34b84a4aafb4b74829557b844e15840fb55798f5607daabbc28321b555d604d957486a7160c1bc805906a555d62eb83a2aae71614a3c55718b06))) (q (q (ReplayFast.packedGroup 6 0xcec98c841f26c23b0c07380250aa618ac14087d304c6364614d8212873b15a40f3832f00b2387c3d5875d0eb61ea41ce83528fa754643e94d6190b2358471a844b1cd135866b092e11c99358642c8aed886e38d242cc8590a9615ec9b08aed1cd210e47264aed8ebe21642a593610af639f4abe8d6108722bb242cc34710b135862b48dc31e2e3cbcaa78f5c95db3cac6ef8aed1f252166084875f038206bc28a85a11bda55f49408e8b25c2380c07288591cee367471f8e631ac2391a42cc1092502357c6a98d711b2236346bb81e70ad243e442c4e8b82124a04abe872d0e3616847458d530c524ba46c64e8b82124a04abe81c1035e39dc6ce8e3f1c9a0394ac48e469cef01641bc832f044e15a40f38da10296046408681f90f561eb43ad87610b821a5c9b38f1d013637226f6ce771bda10cc0a48d7a9cfb39f47c184391ea539f622484331ec139de19a85130a22145498c92e1083e4d840158559077a39f42248e691b223b0c7958f490ad2089c01d8281079e39dc0fc4e7d9cb23e0c6c18f3b1e3e3ae411383cf2a2239de1a98807900e1eca6f6c1491b05358606b83cf0c362a0a3afc5a11bda1d7c6b04e3b80763c9a3afd5871df21d7cac38e3b0ad216840048f0b1d161764a7888870f6a0a1c7714e7387d22e3a715c04d1ef5387e11381f89c071cb438d86289b43160c2c285a11b4237b6004875e9b43562c2c18585029a39da6b5c22503f135860a485130a2a35ac1b28d608ebf144c28a8da08813136c68740959b2e002600480951bc900266f680950012361c20493c52b164d92204ce2b2afa38d402185630ebe176404c80430811183ea28860e9bfb0e04a9394a49bdb398c04ac0091b0e02546f68e1f1bfa380c9e28f5c9bfb144c28a85850b0637f2701ce03008239cc6c68ef5044e3c9c3d98775010e035c7a24e738a2214540f385691d823a542ea83bd0056006c3ae8e030082143c73981f70f661eb43bf8761296e16fcac38f451e160fcc1fd834f080e3422739c041043639f490f80d11ce652da760c0410ad21de43d581f71e4e086c6c68e7d243e3a6606894b69d2b0ccc3df87a9269e18d431682d91d8238647c94e03aaf63c2c1b88f449167015c4594ded9bda02542ec80411b0e15a474a8e029bdb02540048ded1d313a9e3ff8781296d3a662888515076a15241db802b0036361c2ec80410ad2143c2888e990f661ebc3bf888329b653c42f781730dc213fc7534e998bb201042b4939304f241447ab8e990ebd4146442877f29b605cc08f4f57a9e24e547674ded812a01046c385691bda536c3bf87b31ead37b600480951b0e37b42ec80411b0e15a47538e959d2a53c2753c0410ad23cec7538e959d2a221a753c5d909c217ba74cc0410ad21ffc74ac7b51ead37b62ec8099008215a40f384cd278a32cc1df8ded0ebe1fdc3ff87fb0f7e1e043da888329b208bca5b81f729e217ac0ac81c90c32500c0bc4ded9daa3b3c777958d066618b48284095801202546f64e8f8a6e4bb49c940959d4e361c7478e991d420254396871b0c523a5430d93270a6e221c3da939328af09e404953278a1e144426c84df1a553a669e28cb31d323aac99383bf086a3a22993c50f0a2213ea04ac0410ad2144428a80949d1f01042b485110a2a05cc04ac22503ee1ecc3d7877f110602c404a83bd0baa53c474a4e738efe1ecc7718279024937e6a8781f6882b515c05844098a1e1444ab74009881210546fc8e730bae026c0048d870ac63a3c7ab932695db158c7a48aed2a9f4b741e7887f2a1b4ae4aba53278812105473980091bf24f146c385630e5a1c6c723862925ba4c9c974887f257255d41e795871c753a3e28785110f661ebc3bf954e9ce700246fc8e3f19664f1478b8f2b0c5a079c1998d871ce6158c11281f71d1e54343d5556f8ffe1fec3c0954f910602c42f781732afd4c9e04d856325ba508c97252e98ac6143c2898d711af635dc04d85d70c364b7443f888525721dfcaba83a5081e0fc42038d248013010471f8041006e37e46c380091abd37e66fc80411cc537e69938d8d1b0e37e43ff87b51cc63c9e2b492e89bf34c9c6c68f271bf2361c73182270ad255e477a809b0662079c2b4875b01ce0494027954f1dd154862b481f6a64f012c6fc8f8daa424d527b5c635053a098a77ac5130a2a016402b8dfd9e160d9473e4df9852e4f147ae871b0e523e4c35a842b26ce3dc2659c18d0a1e1444ac048038cfa21b2004d5871c76391c1b880088ebf0cfc1c2836b06fa3be4ac38d768b4b515c19f44159bfa10546c3872d0e36145470183cf06e2387c314861b196510566fe8d871bf2169470f85150a260d946f495871ab2015c11080371f1a38240f4809b0662200c2b185d7082a21d4ab78e02882b1d6c20a87a88b4b37e4ac38d591b0e1cb40e0871b035e144470180e51c3e18a406b861b151d102620485a51c2637f4711875f088a37d2401c5130a2a16142c18de906ca37e23afcd871ed60cd404d83310a26144498c8def26c2107c0f685530a96039c0128347264e35646fc8e03006e0f3c02c875f10060d4a2d2c4090b4a562c77a5589879e035cac44ef5a78a3bd4213843d1ec13bd67bb84311e9d39ce28985150b0a160c73983651de94fb61f880bd03ae4fb406e558d8a2614542c285831ce20d94763538f8bae) (ReplayFast.packedGroup 6 0x56caf5c6eb0f471e8c0bc55e98cb6290286fd0df24460dc490444ef89de4f32a6ad4d50161579e42f883b08a157962028478855b050415655e383c650eaaf0cf57202e0de40bf4137826e1172aefc11502322afaabdc7190e4e1ad29c1d3830a3d2d0e09881331685451e0e981cf144542b639e8baa9eaf3d5c8569147230d4146828917121620a148a1417ba61e05ea0bfc17f2af5577617695db84ee0a62aecd08d0d3a4242aebcf9f211a0e1483e55d580ca0f828a3c285051a451aae9c36722a5574639b84db0a39573e0d384c6ab9b101c22e4ccf891e123466755cba22645b2ae4c13b0845571e8e0836b2379571686f9212a227444c8a655c38992130c0b5935aab831d0429055bf8e821462856cf572171405e80b90acab7b139c26455a7ab4e40aaaddc3eb18f956e6249849518d156de08181c2ab6b1b8c43655b3807638ec1bc80590ee156c60a082aaab5f126435d55ad809207e2104c2090f5556ae51f95a987da3012a4bc493292d50260249408a9cb53943d7483590fe221c3df87b5106a07daad3d21106da48baad2c1a92589568e8de91c106da3fd2abbc1032aed568642387eaab3f0404211559d8c9e1ea2acdc041032252daaccc04100060646a6b81f682ff3ec47e282811ff905f60be819102fd1e6e39b879aab2f5624037861125d1457e62e82d3195145060358212a15b457c8568285228156560308478ab2713ac37e5591ab22564c1c4837b1f99564e8a683831fa156467ea916906fe4542ac7c489192956360b782eaab1301bc108558198fe0fa4649557f80ae4c5aabdcfb11fb94cde7e89337229955e6036846906c555de1718274aae71c8438c84f10df955be00d8023011d559e33e813125e9553e39e81d3092a1482aa5d17104fe450a99bc36d22b1117e1a6845e816703ec13940af8d964cda001c0b3000602ba98bc03d262d54be03290d2a62f021c98b888ea9e301941b0476d8eda0cfa740c3f91d0137f62b38dfca9a315bcaa5532583a64c92785d5591e1537662678dd8a5bb15bc96e4b4b80822d2a29ac2830a69267601b899ca977158ca78546d852e024a1e9c3f107a53d3e2b394d089031cdca3641938902064a45ad4bb11693c9e7a78f269df3040c77c4ecb839a3b2a745c48f1d15398e0eb8e629c3f15a470f5527808207daa8cc56325b94f8e0eb93e2a74b135c9d248a98a0e22a2982c3172609541e2ba9506aa230884ab94f9b80923e6a9d3c1dd274d522e276948aa79f072c9e75407839a501a60ac4eb18294fce27693f290ef07ac43b550f818e4b9a948c5112521541e024833ea33f160c2c2919ea94b0dc41be914aa8df44dc853844b225551462b3952ea80702642ec822ea7c312c41dd4d6b8ace01246b553638d2a51ba736c58f0b221cc2657c5791cd92a0e9b18cc114ca0fc46574a61950629829c7c169098d4d960ee852ca6c74d8c1fb83ed1a114d8e54683e914fd4d86143828b1fb948de91b838b06e2404291bd23706e640ca993c06d06bd2a5654a837f06e6481254ad01306ce4012541ca83152a0fb41fc8d10952b2a0c54083eb15294c662ee83bc95070fdc1fa83e915054ba62cb8360a56301a40e14a6f94de29d41f68cd894df0fdc1f48a6e94ef4ac41fb83f514ed4ac653a83f919e549f663e83ed18c9030e0ed80c303853d1693e92b11e9e0de47a252b1a4fa3c9c8008371201149f69588f4f24fa3d12958cf271ffd49f67a7838b24011f262ec87c8a43f45b41b9915c9e8b3d149074f4f86fe3d3a889c36b06fa456286fd0df06d60d9c93350dfa47e0df491850d99fea3e7c815932b1fa141468288281051a47da828d577221d405e80b8283050243ea80bd0d9051a47a27abcf5723fa0a3486f4f5785060a048914f4f870a0db49164f4587160dcc9034f279e4e40a41b5900e9e4f0df41b390169e3f085c5d84f0baace36a277cc1b7036a3bd6a0d82749dc7145406381c29d97134c28e4d278a0e142c6934ec1822a046455b4e95880e135c8894e8b891211fc6934e818bf202f43f887ef0f12208c44693e101b939f6304855e9cef13941d494690a62069c0d584c90e421ef2731c0bb07f651ec9994e47817a0fcc2fc83d49c7f1c6439086fc9c07076c9904ded8bf253ea42cc42d0886110442c8eee9bb311f445194390a3536f60e6817882f707340bd4da18396502a6b0c54b2a0d2666317826290b34b8476a475f93322164774899910b23b3c4cc88590b421d7c0048dac8ebf266442c8e350ad21d7c6b092b110fa1ed43e9c0450fa5216642c81490b4200246ec85a1001221646b08dbd0ac61d7c958887d0f6a367401d81f690b32f1c42c4d61933208941148e35178e357a4ccc9990b420e740048095196610bc6e748598b4221646a94999a5c2370c2d08859873a00223e9c28703f11516289851126c2107c2a5801d0f9d0e766b08287073a4b846b085690ebe143c2898545088210dc7a7822524fa53422a2c39d25c23584022856910b21d7c76a842d1db208940fc85450d2e4d9a2a2c7ad0ec215a46d085c106e23b3a1cecd61008a15a40f388590ebe0cbc6d085130a2214543e98e711dde0a3421c8ed506764c6420f93611d62039c01585530c5615641de8ecb073a359c9b1829b04c61f449c785448fa73584022856910b204243af85130a22112c1b589991d02)) (q (ReplayFast.packedGroup 6 0x549a277c6d109dd565634a95b0ab13167cac4548b8db2522a87bc56f21ed544e14b9512a84f0fe4a1353ef80ca565261bd3ef186e5b9463a4c37856e0b4461b56e5857e3062b43d6872b81565e2cc9596a36346c4112821f225d46c68be821723615b8e2cb855ead6b5ad416a82cf18e93a9e753833ea717074c9c556e1a352085c8b656df803a009404756cf8b1e15e42e65285a50a48041ba920ea50b0e041b4922c99b75b3c94283e919b55b7600f8027011d4ba603292e8adb70da41c0837b24595b668b491a52112474492c85690436566ab6bc58f0c25446645890e7088210a488c50c1a1824312b67d28519e54306860837d2d9e5b42396c04b0e595b562cb83d729e15b4e03196b0aa3b15d4a8e507f887241fab68d275086e448ab67c43508965b3c10d9114a18343148a790c10436485c91156a7ad9e5a9c85e56cf886a112c85950c1a156430410d90eaad9b48dc928922706f2408ab65c1e126415b262cc820ead8f0af460f4c21857a3082b62cb5b05a62de2b61c47f172d4d2e9a58b828ee315a41bc80590ee15b065ae82b9167d4fbe5c28b5d05762cfa7edd6c127de3f6ab60d3ef042e3fb29f7c223043a44d27fcd32b1ff14d2e5c083ef16f94616996934b280541169f791b3230a086482253efa7de3f6c10d8feca7df089c9f756bf96de2dd41f78b76818b031407256bd97560b4c5b356bb87d60fd45c64c319862329ab5cc445085e40dab5bd06d043241ca8c1c21d226d3e9e7cc821b1f4d4186836822120c145ce8b990b70872460ab5acb8505a62d729f7d135044246129bac53927de541a498d3751262076448d4febad6a3fac7ec821f1f8d3fae11282171fd55ad6114821d044644cab59c56d0ace4612910c5690ade15d491056b18b320842b57c599047e0842b56c58504365412b55c46d09955aa6b548fb31f7610d47e256a9ad52112c21b9036ad53403421c9002ad4f10dc8bc569184325a42b52c2ab11313fee7fd821b1fbd453e8a790ab0872455a0bdc1cd02f55a8e2b488b2ad4311fc65d569f87d62e32335c66b0cc64df2b4ec9b907ea26f2aa3c7412a8d5a6e1678c5cad335a6cb4c8fd0ad370874111912ca87f5a4ca1f5699842e3f92b4bcb8307d62df224ac49519515a562dc85b719f144f6875837f1f81449e89e8221044e449a89ed13d04324632b49d6930442089c8965693a2da08648d4569180ae1dc2b47c14921691dc601d877103f15a361eb9308acaf10a421f90368c8f191cb2b54e38132538ab45c56f03f150962ec8099284a02b2b44c56d263932f62468cbcac630744b1856878e8253bab42cc7318e20fd462e53af8e864ebc9e0543182b250c2b41cc7505823062ac7c48f2b1d58c60e99630ad03040420f5679ab8216cca7755bb8b66188265ec48f08fe32f26dec15b09a636f2ac0d58118ca59e46335581ab020fd4add49a3879e268ab3fc5692b3559f62ba940898630fbc64f4c2998620fbc6144c1198221872622c2b9188959ee07d8120acf30fbc62f53a98e824ea2b3bc1d90e8a1484b3ad303277959ce33386b6ace30ea41f0489391264efab37c1a903720392a31c6c502b21bb23d1c6c302b6136425646ed8f461bb23f2d4070fca5002980d30128c6174ab36ca3707d228cab35c4f1079559a61f88c5eaccf22e4a47566580ba082a381c4e10e05598e02580f9024159861be85672811597e0e881c7140909660e3811304b1597692e869d24b1596e2688aceacb3076429046e991121ba2b2bc1070845595627386fcaca7594c16282cd14b5594e52082d31461594699b82892c9f484c918836d205959365378a5eabb70bccaed564b87f631cab24c1a70a612a1e1f48a86a4fb49f452b5621891e5882b23cfd506e6456ab1cd639204957c639087272be159161b5954484b30964a3a5643a16a010482b564181fa048208fc0c707c1030e061811eac7f0164978c03b25e148a6914963f07160dc4809563fa0760dcc91d5229a04a48a41bc9258ac7b2a54812920b06da48a2b1dd02524160e1492c56398292441ab1bc5772c1958d62cb835cac5f151cb17563395ae134c6484c2b826604c46155631838e2b42b17c5490c2558b62ee83b8ac57006400d80ceac53288c1f48a20ac4f01a41b05625982256fab11c67b2c215886244848d19954e1601581209d971c843938419270902be28380af1d95587e08a8ac8ac3b106427584c6a70b09b4324481f822a4e1222dc34d026612349f4881f0f22202c4208151071e10dc22d55ef8b1e17320ccc4dd022a12240e7808107ee146cb04885d033257baae2c02706c1437e86f95c4ac37154c2ac8612ac330b145205617835211d2b0ac2a9054e04f41085503826219f4a8155eb89c257aa99dc1592675584e0f781f1054d584653386c5114a1baa9d2c50b274a1b0c438c84710e1583e2709475a9420564a3a560d8b1e1722b05c03b0ee238ea73ec60d1cf9582626e81150a364e2e9c58150ac0f13cc9d6472d8e5e1cb49598120827f11d4238813f06c1581619d833708e1580e0f8833b0c8e157ab00c26b055145161429144abff1b2c0b184acabfb194437555fb819e070aafcc4eb099105ee0bd851aab9311dcae48470abef4d6c2654cd399a6195c5fb55f5a4b2482c1b59228abe7329424b8cf4abe3132c0d88478abdf4c346de55ed8d86) (q (ReplayFast.packedGroup 6 0x359406187b30f5e1dfc4418dab008238841fc8eafa5b23a1a061cee71c6635042a585051b563ea49c98df304f20a0c02593551d5e5b7c04880612aee030a794d6df0241399e68b8e671da63ca47afc4391be53ca668b8e671da63b9c719944d1aca36ac01d862d0a12142c06b90af0f561ecc418877f082e00440564e679a2e346476b83891aca01947338eeda6aa37ca733cd171a32110c76b4e21a96e3a1a68cc54b0a8e388268bc54f0a9a152c2a3850506fe0dec1b38d171a3235f477e8d452a5e019421a8f4d2e2e112c2228e0d26e23d9402580fd096a00cc06481c30312590268cc54b0a8e34646b484351af238862308363004a4d6a68ccd191c72388421a8efa9c4301242a585611b62363c29c90f9088a112c7798f011b4637da6c7c279051a52fc6fb4d198a8e531c2308435089651347034d178a8e3c246c58f6f298e118421a8f5a88a7345c7c58453044a399a68bcd191dda3ca4a628d8e88a7345c2298e210a1a141c7c8861b0ac60ff441787b50fa6399a794c45302923882786c50d0a12175c1cf4d4d8a1a142ca794d1988a638840238d171a9a3dd468c8561067e1ffc3da8e67050e14e26eec2250fa5353622984411c4134662298e211a32111c7c04d1988a6388468b84371ebe353428685090a16141c68c87f70ff21d7441383fd0c2a3e4430d8f8b1bba3ca478684611976139465c4f298a1a142c1a7857f0b99377628485050a16141c6518ca5194212cc29184992e190e8604d83a09a33114c7108d17008e4cc47c84d1788a6388468b8eed06fe0df41bd83671b1e3e2c7ba8f0d0b26531c23084371ebd345e2298e210a1a345c6c7838b06e60e2401c8f8b1e1a3dd42bc85930f9e00641b18ddd08c2035c7af843329ce3e041df8f912e3e3ca268bcd171bb9100e20180d12819345e2298e21009a3e4428685090a1653143e783451f16151c1b883870c363c347ba8065298e11847af80ed1a221d9420b84330a7e3e04a5d83bf10fe54347944d118a1a141c415840301a20232229d7511dda114ca758f8a88a7114c794850d0a123e442eb839f15fb4ae443f951888a75d447768453077e5bc2229d7511dda5bc4ba88eed009e1434283845307522bf46888f750f9e32c42bc83871f15344628685071f225d4477694eb1f16186c68884a519621d34ba783710c52363c9748f0c95fb3e447c097511dda013ca758f8b0c36225c2868afd289e2b0463f874f05a6345a57ed641024203e426381230e2a1c843148afd09c23462229c4532ea23bb47c8804f0a1a1424a758f8b0c3657946859437270a5c2aaf2cf912ea23bb4a758f8b0c36114c284850b075a5794bab8d1eabcb3e44ba88eed29d63e2c30d8ddd009e0cd46a685050f9e5d642a78d8f2bca0f641ad80330116038c95955e58a123c3486b83711985114e7c88f812ea23bb402783350212353428685090a0a065c382850b0a0e347468489e3075a4a54bae847b29d63e2c30d8d2b0c0a18a438b87490eaa34bc64584e106462c143f68181030e20ec0e1845307b25792baec04f1eea109c7af93710a961f3abadc7530a555d6628485072e9e035c6608cc3295e299264fcca7193e3294babc75325995d5602c8350aea714342839752aea3399cba88d8f2e9e143428395070ff2209c1ff80d71bb95d46ba8804b1cce143428395070fee1fe43ae882707fe0344044850d0a16014c03283511e195d4ea8387fb8ff60ffaa58c50d0a0e52c2ba8c367289a3c32ba7c38b06fe3e2ca758eec813b1efc04e823102ba1d6aba6c63504c50e962eb83a4ae9700dc043480990121ed471d57498bf213741f7954cae8f1d0428f564dac9a32941f88c9eae8b139c44b57438cbe199473e5741863a1a2c398573f8e865c4ab9ac06f2e695cf62e385c50abd5cee34486b4a1af1d4c302853103560f92142c285051a0a0c86b573981022852b9bc07f14655cd62cf8360a27f1a4423b4285a1560a1489f57338aa215242e75731a83609c2669d5e919a527feaf489ff0cae2592af4c6512bd118fe321863f0e6152c6a8387fb07f9042e08594b0ae5f1654109572d94be01fc5b647fb90521feab95c6390c6e1cc2b94c6870d0a157ab93c2cf16a55c961a59488ae4717e41f9861eae4306e41f2571f881e4b24aba57198e825c62b8ec7470df95c6e39d83fb2e32217c430889b111a1a8c3868620ae33075c1fd8520ae2f11b40368362ae2b1a2423b57138bf602eca1357118aa21564211802506c158d61ae96352e1f166c398570d9cda1722b85c3c7077a15243e783caae13195c520865b175d5c1e2d98b34ae0b07bc1215703803e009c04655abab565c0451983eb146d5c061fc83f317d956aead58bf2adff13cc9b256fd83aa0c8ab7dd4d729b55be697692d89d0307543a18e81064556ee39d95baa4e313542039270add35ba488556d1ada2488aae2c5572b895bde046805f00ca0f92b7ac36300d21ef2b79c5b30b6e2e82b78c04f06895bbea0c8628acf31c8438a8628a83b1cec1fa9678a833171c2e286ce8f975064a0e88230f951d7e3af8d86addb1d3c96256eb8b261732aa6c7412a99163e2c79536add3438c1b590f0adc70cdcb7156e78e821cdc64d56e58b6e18720c9c4cf03255ace2ba96b2acbf073cb2f55bd8da256f2b00c68f2c014fa62ff93e89c3f00ec70f55b18ade) (ReplayFast.packedGroup 6 0x176c1d341fb8e96526a061c01306fa0d0c773401388a6030c2bc81fb00263e1c1b8838b1e12362c194c065009a023a009c5790ac2004c72e83291ed20e246c2804d0eca0d441df843d1ef11d967b483891c4116ae3a5852a8653004c2bc854b0b561d947aa832906891d961a29447003a36149ad83730bcf118478245ab8af2004c72e854b0ac21434285834106a20efc6e98f79008210c43738f550b561eac3d987af0eba1dfc44185ef0a6e112429d83f91c2e02b4a67800b06ae3c122d5cfa92726385c13c94bc86a33c84786881b102e4ae43da876510fe0d447aa85ab25823de22d5cdd310a226721a8c5090a1618b421884171ef210e407380f31c2e3af40c68291024d004e2b0837107160e1c30d835110520ca421880131ade3bcc21c944d1bf5004e31683330a12142c2eb8f0d0bce206c40b87690f6a1d9420b84390cb6004c00280e70f4a16acb458e572a5a378a414c54710a620a457e8f0d257221fc96e4afd9ade3c6ca748ef28bcf175c78692a70bcd20a678a8afd1e190d461c3838b06e2151c1a88829068a511c00c8d691afa55846bc48298a8e214c2a58341077e20a2429cd5d1c723944a748e4a9053186c4298d11075220a2688c35d29e235f42308d7890a736c46b48f011df61b9c6c78e8e905320a46be8f811af120a6a63865310523d349b8882f88923832414c6e700ca186c284850708c2370429b8d11110e214c3da84e31f524e4c0b994571c0d194e7a884611ec90d4630d838b06e2153c2a685470a12142c316832908620d141df8d811e020194a788d11075a1d94414803283f7030c22981fb06a1170e113861b0a1a141c1fe882f104e20b43da888110f6387c2e185bf0ca614ec2f34db78a1a141c78683fd104e204a6d3c61b0a1a141c37383fd104e220429b4d198e9a18a2415c6890d6520a60738416900b3534402882907f92066012812083f7152c2b0881903f6186c73085090a0e20ac68c8ca509d2328a415cdd71efa20ac3d5875d1a9a3c24224843d086238747b794cf1eb520ae020834e83f707ec2bc8c9e83f720640b985610a1a142428383fd1a3220bc41587b510a636dc6d38dd71efa138c32d81fa9b4f142428387fb1b4e37326dbc5090a0e398472b8da78dce138a40cc5790a9614342848507103239846cd861b07fa2094415875d2572214c6a683a11c7238f464f83bf1cae10c437384e31c9605dc21e8e671bc5327e2868507193d20662bc854b0ac2151c40c8dd70c36369c00e804f009a0ca46ca8d511b820a34113935b1c3e1eac3d6875d0ec235342e18db10d3611846e34da79bae186c28685090a0e369c1a283fd104a20bc3ae92b90f6a35347868e1f1b6236dc6a894f12daa0ea46608cc30ea618a26d3c28d1b2a09e4141812701f6369a40cc5610ff6143428388190f561ecc3ae882d1a9a0ffc78480d101ae362c743c04d281920662b087fb0ac207ec13c828d0506387440c8ebe9cdf0f64b1347fb8a1a141c30d83fd105e209c41687b5110221ec9c985eb0a6e14ec32985ba86a3030c2bc84531ba60d443fd499da7263ea413c929b1c2d1fee2bc8e5d0ff63e1c4ce93931f5209e41418e171d7a20660278818933b15e428685070f6620b41ff80d71c411fee7c381730ff63de442887b30efe2674710d4471b0921467d4818d1c2d1fee0b980410a12141c37384e310ae1e04a6d8ea486a315e472e8dd300823e1c2b0850d0a12142c28383410ff605cc68c8f790dce138c42888570eba1e04058899d0006002c6c280d106a250347824d198a12141c27684f319811fee6e980411f0e1fec1df8f2121f24e4c7d482790126385a3fdcdd30a1a14247bc83c708623d543fd8adb07522b7a3fdc1772c82385a1a7c2252a61030e3fd8ee7069e114c6d580c30a8e14342838e331a3237cc7d4828d0f6620b41ff83fd01a2035c30a8d651d0e4cac11993d704aa39bc17e82171655346671980c31a32034406b8d65031a4daa68cc0410a1a141c1ff882f0f02388242ad2a90cb64e4a1a7c7fb08a614242838edb1dce38cc3738dab069e221444388550f6a138c9c98fa902e609e40498df2869f3b9c06186e708623b4c2b0850d0a16141c2f7853b29e60ffc412875d069e3b1421e8d191dad53ce06880d7297f02446b254bb8bb22cda974c43108923b4ca678df2900f201c6a650af8a1a141c30d83fc9f170a3470f4f8188c210721d0c50d0a120e823fdc4530186152c3fd8f8b0fee1ffc7c092b90f6a42bc6c58d5d1e1a10d46b78d7909624dc47d48d56a15f1fe4413850d0a0e0ffc06b8d9b0ac201fca044f919b8236546d894cf1b8d0986317828304c13e2e2b0888f1b16357402493309f033e042228d809f031fdc3ae854b0a1a142c21a843f088a112c7b28f511c22533cbaa8f009eeb3c347c347fb88a6030c04880d10a9614342858507087e112c21a87fb2ea60ffc41288270eba1fe4998800106a238e46f18e4b1ccf533c72847fb81a215842868507150a1fec19f4a8580923982061c54701862a141bf837d06f60d9c6c28f691e0a531c2308d17886a3d52542c0c31dc20e2c6b2809101863b841b88ec5071635941c38ed70a8e531c2308ed329e20194abc80c71a2e038c6a0850508722a146f94d179a82153c2a6850503b6070c0b2804b1ebd030e68b8ee71c6615847338ec506e6))))) (q (q (q (ReplayFast.packedGroup 6 0xaf46214d8f905217b41a883390186004c28485050a0e06cc0da80a307760ef41df8ee11a1618141f2846706b2345c4f181851b1d345e24c85ce9a175bacaf783e4905317b41a880c30026114c2848d17105206cc05183bb077a342c24c84f1105e0d9c6d383e515fa3c126d3c50908a617b4685849906a2345c41480a3077613c4417837f09e611846cdc44b086a381cb318d789a1717b41a88d171052028c1de81b31b3611841f286050a12141c06180131a15366e2f683511a2e20a405183bd036606c419c801308a635441f2846706b2141c28489e3036a14146c7844b086a060c7034d178bda0ce400984530a1a14242828507035206ac0d6852513c6342468b8d5107ca119c1ac844b086a381c0c48d8f89fa4ca42524d518e4e0f5c23c4d178026030c2f6850d0a12141c2928d09035611841f286051a1733041b395ef1e0920a62f6835108a6143428485050a0e20a42328d0b077a34241da801b014213cc22596411a7a070a685c82908c2342c0df872f07c9342e2f6882908ca11841a8833908a61424282850703863b8c05083db01964f8468589e308963304282836706fe37dc6b480fd2891342e23085090a0a148c24c84f10c7e108c00e808b105e0d9c1bf8d68905f331c3288cc4905317b41a8845310520ed421a85090a0a350c4ce8efb06ce328a414c82f0bda0d4419c80c30026114c28685090a0a141c21a8f551a86370441489e31a121d941d6899d08f24a54025966f1af2035c54648298672126427987fb10520ef43b2899d08f206e41f28afd8c0a58324cec46907b2070a429c1510f1e4c340bc48058896381a2f6c3510186114c25884b70bda214c4028523093213a44ce8d16950b0dfc6c2499d8672004c2298505105e20a43b288812e1a18143984881886a350a428c8290eca4a54090847901f6164c428482f88a6112c21a8e06900b214c1d984530026030c1a885ed105e12dc258844b086a381c7aa83390a0e26e43b28d430a0a4d0c28389b91a8614144028ca500960dfc6bc487b94ee3292429c4530026030c1a885ed0b8620be25b84b106721434282850709ca13ac1d489cd1a2a112c21a86510cb63d546a18e071a26300c3b2882e90a319242af45ed896e12c41a883390186004c229850d0a0a141c2f683bf09ca13ac1d48ee11a823b4c4e68d1508721d94328865b1be6344c601882f85221ac4324882d9cda157a2f6c4b709620d4419c80c30026114c28283431dc2350476984391be617b4291849909d25c343fd83b90c0a1cc43b28829803e00bc09047fb80364e122f6c4530b861fec2298013018612c41a18ed3087237cc6a08ee1096e0d4419c85050a0e0ecc4128765100a012c6b28ca506e63b141eb85ed09492096b4e89a8900b0ce43b2929508f2164c1eb85ed0b911fee25b801308a60d0c2e18d410a0a181443247658b221a342af435188a60d441d783b10b8714342838cd909ce1264201ccdf0ca233721a8c4530b8617742ef855100260d441a184028b87143428485070756342424c84f109f334343288d0e88071854061801308a614141ff8523093217246a58ee10e62118c68b43ff8a12141c67543518a1a142428383511a120ff61d58cea86a30d4424c973286a317742ef80c30026114c28685090a0a352c1a885230c521cc4685846307563d541a184351dc10d462ee850d0a12141c6958d090c521d241d584f881870ffc22980c306a236ac1ff845301860d442b283fd0ff638ca1fec3ff07fa114c0618351080638ca2ddc2472b11100e1a8838b1aca01947768351071635942dd861b0a1a141c7d487b3105a100a2ddc3510c3615940258df31f521ebc4418eae87ff0ffc06184530aca004c1a383430f9e0efc01a804f0b76170c1c58d6f1aae357487c8fa88b87186c2b28db70ff638f22ddc5651aa2366c1c585c287ff0ffc2dd80c308a6159400983471b020e2c41445bb8186114c2b280130b760e2c2e184490f9e013c6f145bb8026114c22483470f9e013c6ab43ff87fa16ec22980c306a23b6c2188ed307fe0e2c6b294e90aa64ba21ffc4531b4e030a1fec0c30c3620143b284530a1a141c1fe8825104e1d7444083ff07423c02402c45301860d4400988048ecb114c061835100261d94402c37107163b143fcc3471ad11d9622980c306a2186c2b280131b6e1fe47628ef3077e1d943fd8e388ff3030c30d850d0a0e20123b2d395068e1d922ddc4530186186c2b2850d0a0e1fe41c3869b07fa209c416888110f64bbc2dd48298b86395a3fcc45301860d4476b80130ff20d1c6be47f988a6030c2b2838b0b8639421d0c6e70a6d0d462b2837d215e10fc41288270eba1fe41ff844b2662223c21a804306a1030e229856501860e84773837d087e3dbc222844b086a3df470e8f5b105211847848d4d0eba1fdc542833e905303f420f84b107890ffe1b88d4c8743375c00983471b160e2c06184530a1a141c06b83ff104a4ae41d08f25077e1f3c7be804f0892387240bc74f0a5520466be84431aad201e70884431ec91da621e882e8ecb36546a88db11b36201c7c540c38186004c1a140c38186114c2b285090a163b9c6eb8043087e0e9c21a833f1ede3c947ad87f7088a1d747be8d4d09623c242308ce0874f010c1d08811067d0d466e08f911b6235442a994e91b8d027e2868509013e) (ReplayFast.packedGroup 6 0x142c670826d09e613c45808d230cb6301c17e8c850e064c349dc49d38b86114c284850b13a6348432886571a46301c16983011909274e2e180a108a6142c4e089d31cee1e4a4e9c50d0a162fe24e0c74b13a51e4e673865119d1170e061801308a612645388d170ba2114c24c8013018602842e18793138229c468b8a7509f2143436a944f0ea614c40d384c5080a11847258aff1a3604542708d8f1db60d9c7804a758f7a0f7c0d583590a621d4c2e44a719382114c00980c308f6028424c85c30f26142427284f3105e13e41f18a710a1206740cb81a11a6a2c245488115010205443c7930d0e05270622980130186028424c85c30f26142438c8ac11382345c29284e5105e13e43028a711a622c241fc81151522385c063872d01c929c622985090ca20b545d144f98a1a142427c49c18c4a58323c9c4f12876225c68b81ab1b621e4c57e87bc8f27143428485e79a1a0b4c63d45c38932028400984530f261d2c2f385c31382274e27396492b79270628685090a0a26dc66b89b507be1ef42338359037e214e36787308bcf004c1a187930186114c2848d171dc2139c21a8ca31eaa0d9c2f345c38a1a1424b0686051c7e170c66b47938026126405080c308a614343c987190a461d4c68b85c90b260f7c20147938932028400984530a1a14240cb8793274e214c66e89c113862bcc67e81152bd2138444087270e4239f476584190c92315c4d7c25728e922061ef87bd08c20d640d983930995214e32882d5170d1e4e677865119e11b5665a8651196d106eaf883de87271b5436c855e814302841c987930836126444b96b488370e4c00983430142114c42988810a1a141c1c98cd90a1233ac1d989b90f26028419c801308a61414230841b097a106473e8e8f088a0f947088d491b9a06ac063932f28923602440c435088a3d42429cdab08a602841c987930a1a141c66c8edb1dce1b9c2188cf71da638fc23083e5018e53cc53a47938726142c2838ce30f260e4c05083390186004c22985090a0a142c68b956d135e33846738ca107621d3c3548531275a06b453883f919ca1814b9e86d50e6120b663782d319cd1e4e1c9850d0a1633521c9c50d0a1620b442983a901421e4c1c98d050a0e34042298db111010e4e28585070a1a34048108cad14fa02041c947938a16141c2868853075220b468089c701420ce44e9874f20424e9c6568a7d15ee0fe42708d031a0e55cc3c949d38a1614342838d01112e31e41698d04905b214c1d480a108a614347308ea5093236c468d95e9105a13841838afe905b3984286885307523a9424c89d31b8e0ebc050801308a614146a48eaf1ea220b43a985d09d4b371c730885307520ebc050801308a614342828507139a344c3588ea51a9220b475fcf511d5f10d421c8edb29d63842416c33910593a96286850710a60ea47308d131962371c35889cd075e0ce400984530a0a111421884491b1e3504769882d897610644164e6190a60ea428685071cc20b545c64e8f8896112476d4e678e921cc2730c85307520284725cdb1112e114c28686511ba70b4c6414db18e964baa429c0a110a636c46e98dc69c7333141698c629ba7225c009850d0a12374c68685d10b9e164c86b4e21859e2e826e9c2d50a120b4c5b14653889210e43298f009b8f028406180131a2e114a6e0cf0506ce3b826d8c5090a0e214c69684530ca2195c6978c0b0a0e142416983011915369e06383e490a7028413683390186004c229850d0a121414283849913c634241d58d170d62214c64583191a161814b9e8da71739342e2838509198214346848d0b1a55214e050885304d9363e1a394eb1aae381c1b984611bed345e7bc844508922e5677095011c2d214e24c85090a0e0b3c5ce47938e9a5bbc37e439381223602136c47b0186114c28685090a0a065c0d0850b0a0e33fc68e826d1a3e52bca2790d70c0a1d4c5448b01069614c40d68cb9010204540a88793101a0e4c21a84451ea218fc20e426d8a1614242838d1d112e321413682d31a4109b628485070a1634748108cb907f22a22050c5090a16141c26680a104da345c68e84f316020454284850b197211ec0ce819703422e5404288529a2f1434285850709ca0ea46804bf99a0a22063288d06905310d46b245ed8a12142c670426d8142142428583b504da33821dac50b06a3141c671426d896e12c41a880a1099a004c229852309ce13a419c850d0a0a142c66a89af19d22bac1d886510cb6339c5fc9729022a09b473e83e5037e1cc2136c1970a16192412b826d28ea314a1a8c0a10a12142c2838ce319c212e425b84b10142030c00984530a0a1494291834306a20f641eb83b52af2070c4408d40876b14142c9859b1a961cc21a8c50506ba58d42c98d4a8143030c00985090a0a141c1a885ed1052363c68b83b50776006c05088011dc235046d883e5133a14946754db18a12141428387190e421814b86849919d5345e1df882901863b842f680130a1a14242838d171b6234246958cc11a170fe454680c71a1536c60618ee10932174268bc82901860efc77085ed06a20ce400984530a1236c424c84f1105e345c2c98ec506e63594ab780912a1e0ef26d8c0c31dc2004c28685090a0e34243028db10b8a12926d8c5070a12278c2af8d410a1214142838b9d0b9e1ac46d3d41b25a6)) (q (ReplayFast.packedGroup 6 0x1434284850509e6149c96281ad083620443598af914fe2e542468115010238346be8a8f80965902359c6050d65204620d83fd014214245ca8a8f102212340488d7c972b14242858a7519712a3e05085090a160fe45448a758d12528a408ccc301022a3a20dc3fd0142149c96281ad09e2220400984530a12141441784f908360fe4359860510211ace19d863f07ca1ef420e842306b20eac017855e8a4f0ff427888810142030c00984530a0a1c6438e874f0a4e1d4c27c810107ca1ef420f83590b921aca440c0a108a614240d596ed258a1d4c3a5882f09f2031c414c41b07f2204669886511a65106e548865115250ff6050801308a6143428485071a120ff420d80c707b22a3467583c50a0e142466087cf009e01340408810883714242838ceb0a1a14242838d0908361ef42858d1d07fa11ac1ac8cc113c60cec05080c30026114c28283ab0abe190c35985cd105234b43a687312e822e7418f8bb1188607fc5e148298a12141c2828651091634bc6a287490c7d1ace68b8f69077e194e21f8ee088371424283850b1a3a0ff42358cc10a1a342405080c300261c6430295ef0a12141c3598f69091634b21fec5070a1233042868d0906760284061801307fa0f94302848d2bde3da21fec5070a12278c2868d090a1634740508013037244fc23b87270d1a0f7c1fe855e84db0eac2af40a18a1a14242858507014209b420d8d1d1a12194c23083df023e18145468d2b07f23302329c0a104da14342848507083634244f1850b1a3a2794061801308a61414324846706b2330444087bd036606ac0df80c7151a0fe46758d2b135e20a432986cf1ccd20a628485071052063c27b8d2f0cb60c1c605480594ea20147694a75886a3d7a414c5090a0e2a3466094eb010202444148d78935f3d5421a843917292206283841b04da1424050850b1a3a1434684864919820d641ad8469257e278c4f280c30026114c39786051a560fe454688811dc626bc58281651c060d1c02593d7173a5bac86049af8a12141c136841b0a1a342430280c30026114c0b986530612302c08d80931a16385a440c5090a0e076c0ef8c8b0ca60c241628c0a8ca714242838b051a5e13f42708ebf1a2d19261ef83e10e4e170e0dc84788837194c13680a10026142c28389af08360cec32488811a5227d42e148818ca6028413689af08361924302833b0026141c4408a7509d60ed441285c291030284329826d135e106c324860d0026142c283846106c600643e78ce309d60f02324c50b0a0e1ef41ef81b308c234a460a8ce2883726bc329826d0142004c2838bf908360cdc32487bd110206cc4fa89378da2132a324c653014209b44d786590a0e192466684eb194919260508721099637fc329826d135e2fe420d860508ce0cdc32c8b090186004c2298507180e0fe432484eb18762a62324c6050e42133413680130e1606740cb8507104a140c5778c551cfa0c243248bfb04ae4cec49b8798980f0284329860504da26bc32c85071a7213ac6794bf98cb2142c2838d29149313ac67149af84da12740508c071612114c009826d0ca62fe432d847b0a0e106c19b89af1102007c4d4897d0f9e26e457e84ed11ed26be0508653180e106c2338337161209b400981970a0e1c846ff89af13522b846278e7d0c92095c08a960e935f004c136865308a6030c0508bf9099a301c584841b066e119c3908dff135e132c30283f9149230ee0d3932100e20d1c6cd96eb1dc126be3028721032e141c4f78c5b135e2c32524c721032e141c46e8a0d149226be73e8649022a26ba603c013014209b4329850706761274230841907be047c3028e7d135223741fc89ee95170f7c08f860515160fe46924bf98cb229d4230849c94eb0f7c1f0872128b5196626184c50e425192329c26d0142030c00984530a1a142c2838d01139a273c53a8d150ca2344c34486591a2e194c26184c5072606c42c984788ca7114c00980c30a16141c286826d1a0229d468a86511a26196468b8cb10cb6028423d840508322fe41a38d8f0892194c1b98d8097f3143428393c318b232c44e789cd15fa2bec9e686d92e7a0f0c66d4afd89c201f232cc50d0a0e09b42858d0108a629d468a86511a2632c432d89cf139a028423d80c300261414266865908c210642598bf915fa13b457d807d18b20c6c6038dc10d6239b42e64c07a6fa219203ec11500f92fe632c84050a1a141c136850b1a0232c4061801306861f3c02784ed15f604546c78e168cb31334286850704da114c53a8d151962196c32c80a108f6004c0cb870515fa13b457d811516123164a31807d0f9e013c6ca80351bf6378c5d1d0f927252c260b793e680fb06740cb81a10e0a518c0bc807d27552bf6283826d0a1a336253ac50d0a0e09b4061801308a629d42758cd894eb1b4468b84a50d621bf2376c5070a120b545ce45c3883239f2136c0a10b8609b437689c10a1a142c4e9cd071cee33a2376c26d0b860284286850b0dda069c0d481ab0a4a078c26484c50e3e1c8421087bd055231e415c8c3a8ddb170c4e9874f04da4e9c29884e50dda29c62858aea8ddb004c13684e5068613342e180a108f6114c08a865b0e1606740cb81a10e0a142c38186ed0f3a1e440a88ca100fb0dfc03e80851d923c3440d8e330f6a5a2a136c5c308a614240ce81970e0a) (q (ReplayFast.packedGroup 6 0x10a47aa41df9dce3dbc214843b1eb612c47be40c38026141c0ef80c30af60e7c1d484b107ae14ac5398ca488a7186c77040c38026077c31d87272c0a182430680c30abd0e7e009857b0aee0e7c1fe8ec91dae3b841c3861b1b6d0ff620183fd1e1a3c8471e861b2961100e1be837b1ed10ff695c87f71026209c85795071cb90e7e00985770af615847928ee71f0e0df41d38dd683bf1c9c29984f881871c8428380c3036206a496289b907525aac1f040c3803e181439787210e4e141c23b847507ae1f3c0508e77135227bc1fc88dd01863b8c25a83c28187141c73b93f311ee07c40d381df182a0bac4c689f512fa12341628afc814326e44de899f29360fe4469401388a6004c06180a107fa0e7c36a852b258a13940d584030ed20d0c3de88530ca51e4e1c987310f7a1a341d8855e88070e7c05086d507fa14ac27384e50f26114c2868a7508051b56050839f0ff21d2c3a780c308a6143440286d50ca629cca978810900b02841fe839f0f261c5c3fc80c30026114c1a187cf09ca0064027852d035211dc869880494ff154c2ab835914fd1fe6009839f0ea60ff473b8453018602843c987190e9e1da41ef8359068617243294793873e0ff4286850b0f261fe43a78d051cee339a3fcc39f01420ff429584e526da4c8c3fc89d3833a065c2858c6f15d64f3ca1787028ff30e7c05083fd0a56139c272850b19d11e4e1cf83fd0142004c229850d0a161e4c32887f90a564b1427381ab1a0e1da43de47f988a619441cf83fd0a1a142c3a589d28ed31da43fc47938d2e0e7c1fe80a108a6142c38c852b09ca139c3c94a8b8e321c9c35b4807972e0b3c64348059ed2110c70b4769875220040278769100e12c4402844308723d32402ce0d0856381a3fcc7f9087e10f42158edb09623b4a3fcced7086a11147a684b11ec9194e3298f688bdb30f415e8b8c883713b466c439f8142004c2868507073e32c420d846f94e60d1c237836f071235a2237cefd06e635f220dc5070a1a0e7c658846f0142030c00985931ed2106c1c485ec88df141c286839f1962142c68080a10026114c1b0801908de04fc3448d130a0e143465887cf09163d3421a8ed688df0d8400c94f10142004c20287cf100a34441bf8ed6873f0ff405080130a0e11bc19d87f908320e7c4d48e7d14fe0d641c9855f0762178253fce7d07be0f941d881b9227e157a1cfc46f07fa1fe420c833b0142004c1cf8a7306861f3c1d4801f1cfa0f7a539ca731dae0d9c77e4a7386de0dec762439f88de0ff43fc84190676004c2838359073e0ea41d889af9372157a1cfc7f906b211bc1fe84190676028406180130a1a14244d783470f9e007c2af85d514e60e247b48f1b1ca20e7c7b74a738a1a14246b78d851aba362c1cfd0f7073d26be3fc835908de11ac1fe833b0026106c539837b100a214c3de80c70b9a350428289ae94e7106c3fc835908de11ac1fe833b0142004c2828d451dae0dfc6be88530f7a031c2e689af8b9e1d3439897030725214e30295ee8ff30ff4050850b0a0e32ec1da83a910a61fe420d88818b26531c40847f98a16141c65d83fd076a0ea442980a10186004c3fc8f690b262202429c50b0a0e2a2a3fcc50b0a0e32ec009836f07121fe4061801310a62206a9f836290a7164c2f6c3471b0911be1fe850b0a0e11bc2f688518752338a408c8051dae0dfc6be480587120dec6b245ed87fa030c00984530bda132c0d987bd0c0a57bc4d745ed87fa142c283846f13b2276c061801308a61c841c983df0b2626ba237c3fd014213e423787270a671c841eb94a908e911be05084f906b20cdc1fe80130a0e14cc0dc87bd075211bc4dc839288df030c0098453135e028427c853308de0ff40dc87bd07520d64965850503761cc400985ed0e9a17322f6c0130a0e17243aa8c7118660aec67a4533814213e41ac833707fa004c28384750e3e1a3429387bd07620ea42af801f100226a420d80a109f20d6400984750d12173a293c1b307b2132a27cc47308e206e439383e487fb13e41fe80a10026114c2848507198212347a6843508723b5ca808e0c89f30284284850b0bda13e44088d2289f317b41fe80a10186004c2298527066e20bc27c8359110226bc2e485330ea618140d481dd0a561ef423a850107560eb41df871f0eca201400f8850905f5bb434496168bdb028499183fd00261d2c29592c509e206a42f684750d121a441a1882f0b9e106a408c45310221d3c3288d2090234c8c2858509190a4db45808811261a1fac9e74811833a065c38145e789e2335a293d3230a1a142429381a9035611dcb8a872707ca179a359c2d31a19149eb7692c50e2e1c643a584772e4213e220dc0a101861aca1fec3fd11020284229850908362044293936d10a6140429548538a12106c22980a107fa220440888290a4e4b140d6801310a626d6286850919ad214e19d85090a0a181431f83e5083a11ac1ac89b510a520be2848e389053328c53983f919d92046282949b03c21c6438e874f0e9614b408084f90a02107c21183e307ca156423692890385106e1fe88810142030c00984530a12141420d949b29564fc40f087190e3a1d3c2968101105e13e421183e30aa60efc2e486b39ed20dec770441b87fa02842298509083614ac293c74f0ea61d2c414882e88370ff444080a10026) (ReplayFast.packedGroup 6 0xcdc1ac80130a0e26e41c985770c5221ea1edc47909760f7a173c87f25b105b606183a9013e06cc60a8e77037e1414009972b02da588433684a50af615dc76b83fd1edd05b606183a907be027c0df850500265cac34487310db20d6419b865307520f12061c09f037206cc009864b0e1606740cb87050a0e1c9c390860d0c120f7423b8479067618ec06184990d5e194c2c78ca527e630543ea40c38e4e027c0dc83dd08f2004c31d83db0366030c60a866d0af60f12061c727013e06e41ee8479002618ec19d83db0c0a182430680c70366192c385819d032e1c1406193a72b7a58dc329858f0e1d030e302850728fa0b545c040a1858230ca04fc2e70186027c00985070a66118423380a10f7a0ea465281df094a1abc0b58ee10c523b9c30d8cf282d714141be8f551a9610bc39884b71ef1028604f82e7094a030c390809f05ce14cc23083d7099605ac0b686591bfe1814304835b066e16c4009864b0e1606740cb87050a0e1abc2d484eb0faa1fe401983c5178e194c02780a10cc20ffc1c595df1aad1fe64fa86d511ed1f5666686d515c11e561be838b1ac916a64dc97430a0514ce009850707c20f941d48ca503be16a4357858e85cf027c24c80130a6619bc17380c3274e39dc385819d032e1c143b4879385aa2a923b4c64b05821b5461c872d85264b4a387ccab15b21b5627094610e0514ce00980c31cee027c0ef849909ce5d144e08531034e048c23083e50b52457a173c013018639dc04f81df09324e9c173853309ce14c40d3812308c21b52299c09f01864e9c17380131cee077c24c85050a66133429893ad035a32a42d4972b0cda15dc3148cf907f229e236ac6d507c914ce04f80c3274e0b9c0098e7703be126438783e508ce1184009866f0a66004c282972b0cda1cc42bb84b71ef23b6c7be8e570c360df4a58470f8026077c36ac5a9195114ce0098d431a8210dc14b8d3c85cf004c73b81df093211ec1f089c108c2196458484cd00f9077e2bd834280fb004c337827919522bcc67e807d18ad030e2d8809f0026142406181df0f7a0f843048605066e11841ad82e70932194c29983c519dd194e2bd87cf003e157a299c013093258dc29984538026142422945338a1214cc1be838b0b663b4c6b28ced0ca62b043968b07022a37ca299c47b0026192c387819703421c1477086a31eaa0dfc44f84370f2a0542173c6090026142428389e32dc615ec1e28cea83bf0ce406185b1013e004c284850703be0b9c2118461005e0f9473e85770b1e330424c86d485cf004c06185b103be027c284853305ce1b562298cc48c6f15dc336445388a60b341498bee8b6318341ac83e485cf027c06185330b520f941ac82e68b53004c30283d72c6e163e6e0837d06e23b12173c09f0b1e030c29980130a0a0f942d4831d05ce4ec47708f5506fe18da173c09f07ca119c282831d0e62177c1ad858f0186004c1be838b1da635943298531133a1bbc17386de8b53027c06185330b5216c2329c52503c23b6c0458433009637ca2d4c37d0b4214243148ee70c3616a469845b1813e030c29980130b624ec477045b1813e0f942c780c30a66004c282837f0b624ec47aa86379b0a10dc2178e171ef2012c292899d2566060c09045b1a762352a2c7c09f01861294299c33900261424283849913c614cc1f2835919d60eac2af866918160b245ce453393c60ce41eb8e7d291e19a462182b31815030e04f80130a12141c31e80c30a66198424c8c0b25a60acc62145338a0e142400985330a0a16c431b858f2e5518de28485071a5a004c31d860507ae3544b1b8d31035214c467783bf2de637022d8c509002618ec282858f2e560f5ca4785a985aa0b045a2458f8c7618f431585090a160c6418e8bb11a8634fc0798417106e1f549458f6a8a6718f429940c3802618f404f85090a0e1ef430280c30a67330424c8cc508a70b049698c2c8187004c2a5858f014218ac284850707fe34ac4f389e9093234c41be838b0b6216a4061853308a63b22299c62b178e35bc229c5d728223c32061c0130a96163c06180a1802618ec31e862b01410ffe009863b0c7a18ac050861b01870df41c58ee7178e362a050c5090a163c8475e8f5501e6105c41988151ee9027e00985090a16141c05083ff0e4e030c315863d0c7613e423a83d703524b14660848d1e363d3475b80f3082e20cc40a809f1d39030e39396050c12004cae4835b07ae030c2bd87cf003e5b8a061c605002614242998e7d0aee030c20183fd08a6330a1ffc0a10026142428285070f7a0f941cf835906b6077c061853307fe15dc314840319824db431b440388063b5c1c38ee08c6f4c8c2848c6315be330c08a861b05a6385c6629371105d0ffe00983390a1214142af85df07560ffca4d92c5105206b431492c70b9d14ce2848507003e269c4f188112936022a0efc3390af61f3c1a1801f04d9030e7738f6f088210a470e93711eb5028606187bd0752077c1a180a0873f5cac31d853281430f941ad83590f7a0ec41d4833900261414283839f0142157c3c985338c6e06ec23a40a18a0e007c05089b9133e52ac0458810873f0ce431d84b10abe14ac4dc41df8026141c2bd85770c52077c1cf8ed71dc20e1c30d8cc90a5612c44178cce873f004c2bd81df0aee141c2018c9f194a186c2958f690962)))) (q (q (ReplayFast.packedGroup 6 0x1c5c0d0960506b209b408e87190a0e29fc1ff8403104a157c1d887bd018e21ea201c07d023a0f0c00943ff80fa0d64136811d0e321c54009850728d20ea49f986f50f7a0f0c06383ff1a7233341fc8a9887ff141c1ac845115c20d4658683f9141906861ac826d00fa1c54009864b0e1606740cb87050a16141c1a8946927e61bd40d08b0286a3142c1ac835087871d343a4866c876b0ed41acc26d00fa0f0c2918e770eae1d2c3a9874f023a004c325870b033a065c382866d0af615dc1ac83ff0e1e163c230845508060b4c639445599fa1b5457944038b663b847bc842f1ea90ffe1e1801300fa1c7408e826d0e9e1d2c3ab85230a52519c1ac866d0aee15ec73b850502d226742c7915e86b339dc1ac43c38026047403e874b0e9e09b4336809f1cee192c385819d032e1c141e193650e1d0f0e04f80130c961c2c0ce81970e0a13a4387426d80fa0f0c3ab874b04da1a5c00985090cde0ffc39684028787141c284826d0786322c1688b9c8787141c2848cc100fa142428387551a560fe41268a8c84db01f4136875708a909b603e83c3023a1c6400985090a0e27944f18d2d0d5a1d346958cc1013e0fe46758a8d018e16c413687bc88ab14243a784548787142428585071a3a1d3c69043b383c214b208ec07d0a1204741d9874f0eae0f0c22ace21191d0f0e1d9801300fa18f408e874f0eae0f0c28492d308070b4c1608c1c8787142c28483ff1a410ece08e80130c7615742ad854b00fa1c7438c87170a12142c2838d1d19820ecc1da8475036206a40dc813b0f7a0eb41e18505091a3d346be8347289211521e1c5090a0e01c4040966f15190ed603e83c300250ece283811d0a1233aa08ec3b500fa1c5438c80130c760ecc1d4811d098e06c438b850b0a0e338c23a83c38d5a12921dac07d0e2a1c64009863b07660ea408e938f0e9e1d2c3ab83b515960b4c57943b580260d6431e92d32d0611441698cfc86b3142c416411d80fa004c38a87190c760ecc1d4811d06b20ed21d9c3df0a4e1ef21acce7700fa004c37a8757023a13a428589d319d1047603e80130c7615742ad854b0aa61c6438a87170186149c3de83b307520f0c9658475252a04743a787530b92004c0ef840306b1047600981df0dea1c7438c87150a0a141c281811d258e100c652411d8c7619bcb10811d1e9a115676b84371c190f0e35685230949030e2e183e4813f004c2bd8577080501f606180130df601f404f83c30d2e128429543ff8a12142c1698c8481870f0c03e85090a16030c56093a719c1030e1e1807d07fe0f0c0618e7700fa142c67484518026192c385819d032e1c1436a40c3802601f4325870b0a1206740cb87050a16030a1ffc5090a162c0473b8aea8787027c34b807d00260ffc22883c288a718e431d938e8787142c28385091a3a338c1d486590c7619b42bd83c288a3004c1ff807d0a16141c69485091a3a192c385819d032e1c1467184ed0daa2c0a1ffc5090a0e142c03e8d1d0026292428485070a16347436888512b8618ec32c43dd915e05ae3f98322813f01f404f8d270a0e142c00983ff18120f740b58d2887bb1b84285809f0a0e01f40098d2707fe0f7458185091a3a1144339863927e6338a228c0130af61424283850b1a3a338c27683ca87ff142c28383dd16060bfc40343dd8a16141c325870b033a065c38283dd1812199c0d043dd8a16141c325870b033a065c382816b03431b54694416b8a16141c4ec89db0a12347428286d12e865d041598c40813f01f404f83ff00fa004c73b81df07ba4e9c28284a10d4e1abc2c780a1298e151c2a9860d08a619cc53882790a0a004c353845325fa1abc050807108f6192c0cb81a10a1604540a8878f107214cc266845108aa10140b58ce915fa314a299c1a108f6065c00986af014201c408a81510f1e4c34285889718de5c9c67484e12711114e36884e70e6206b429843ff9cee142c65043dda74e004c325870b033a065c382850b0a56139c1ee8add0daa32fa1eeca731102100a0b6c593298d027e03e85090a16348465c848d013e4db4a4d8b01151204540408e0d26d635f204fc50900fa142c009864b0e1606740cb87050d5e027c5448ce115824fc458080c38daa348a04fc07d0a12142c1fc92cd1a3d01f600985090a0a027c0d581b9037e031c03e80c307ba4b1424c8531198a2a4467783f909e234c4302972b02da19b21eec0130a1214142838a8d1a5a33041fc8d2b0c0a5cac1ee83fd8d5e18a21eec689002611d4211801d27fa1814b7b881087b7523c32392d2818701f406186ec82db15dc31440c38d2e027c0d580130a62030c0b6857b03be0efc27894ed0c9105b6061809f00fa031c229816d297e0d9c0488d6882db0dfc1b98ec48187027c0d592c50a621a5c03e80c7037e004c284850507ba0f64233972b0e621bbc336857b0aee18a41e2882881431e545428ee080fb027c06381bf0356004c325870b0a0a06740cb870501865cac0b680a1258a4e9c24c853109ce11ec0ef84cd0cde19b42bb862907b60f7c23392fd00fa1c3c3b48a0907f22bc21edc01303be0f64258858f291e0d6661382c119510286061809f02da0d641ed83df07620ce434886890d2a06fc28280132e56031c28389af0026141c2bb8629014251f21edc71f08d6149a1acc0c7037e06e4282873107b6) (ReplayFast.packedGroup 6 0xb5459645e785920b345c245d39306260401945c3a5a612822d4c2d32c311696079974c8b1f1c9cb6982aa8b1730641598bda8b133c2c6cc4541850a479c14090ee8a675a545c285b3170514b602185a5015514161678c98898f01045d1446f8aae153c2e54269a6c65624aca4231863a04e4adb81a58d160aa2077c2690549016e2bc85930b9d003e02081f30f561efca0182350bb215bc3d788830f9a4a743da81e92b364b640e4873501de082c007805b08de1e9a077c53d0b16098c43780ef0349005618c831d061e2ec46a08e310a0a09e418383091d0a36a477295330a663bac26385d927261eac3df82310f5e220c3d887dd0f661dfc3e6932b046a08dc2b78041042e0052263c5331dd6141418d831d1d5a39ec14884c6802b176416d82dd0c5e0a741318015001a03bc14f852d038e02ac0ea8ac48a673a1477285d91b5254cc718850504f24e4c3d587bf04621ebc44187b10fba1f345d8932b046a08dc2b78041061207a46a0830f063a0c6414982971d5a37c416d82dd01d6085c14e82630a8218c43ad805b028e14b60d287f110de14a461293bf0bd114a639c873305ad14162828e3104f614147188bb1063a085c293c29d1649141618d831d1d5a545c73d9471098f3b4421c8df088df18c497a44558ade5524ad844538b0a16fa228c6af276103d607a8e588837508ca6d441183d602643ad43658d5e126a093c3cf16dd03d66e780f506ca3b7207ac1271b0611442298caf078e049c6c18dcf00821144229804d0a2a54bc781832f03ce143c28883991d423dfc79d80990ade176422a939308de185496c887f110a1efc3bf8231015a02c40688159296a023454180530d961d6c257841b04b604d420880f5109111be0938d8308a2114c2bc85150a2217342a8956f0779115604c850f0a2a1ecc3d7877f110602b496c80d10c2a2982228cdcf1efe56c43d788831d4217642b7850f0a2a17acacd8f3b07e60fec5c643658a1e0d947c192e11ea610dc21480091ece1abc2524365889610d422a8e12824f373c0938f830ae60d9475084c72b350d96750809908a215cc237804103ce351c28985050a2a08641138e7906ca3c0c19784c70a4e02b47bf8f3b0ef21764a1287c9269a461404e87a90dca1b8c9c9825b0bfa16243f044a9a8b2223a093c12708df144c28a805700b212a2093cdcf1d4202642378edd0af64b847a983330a4e039c20d80f31c263ae40278e190c7a0a5409382fb0ce5149e02081e70ec61df4293446f808215d4237888f0ffe1e04293c0ad098f035c79d446f8a2614541c2836d1b0e0ec47814455a78a3d4a20dc0ed01d6106a229cd8704360e740048dce88a318bc316841b9d7244847a944038aea0e0ca0443ff8ad2089c71d94152ae1082610481f687fb562406697348787137c0e69396876b1354451426d810205420d0c4d728b9067626b85d327be228a08ec68908e1028638086ff080e1174256809f908e20fa03ec1cd2775004e286801300fa14240d0809f0a1633fc24c8d0d05aa2e2a009c09f0142139444b81a100fa004c28683b50932047464082cd05822f743968c1a823b027c0d083b5093202842728013023a13d4229866d0af60f2a08ec09f03420ed424c80a109ca225c03e80130c961c2c286819d032e1c1408e82d315fe1b54136411d813e06841da8499014201f4009850d0da250ec0d3961d023a11841848671287a15ec2c783fe876b027c05084e5112e068403e80130c961c2c286819d032e1c1428589c9138e32b463c84a10e9e40843578ac114fa2bdc1fc82c50daa340c6008d070cd618a21d8c59306b9028605083b1013e225c03e850d18da0b4c66e43b18342027c03e850d0a16126466a40a18342027c03e80130a1a142c0ef83b109321abc656858f0c6602821d8c09f0a1a01f427483b115fe0b5455343b1813e139c1fe426d9ba6346a0d0c09f002609b41e181a109ca0ec20d0c3590af614b429581a70e9e53b40d043b18026027c1e183b506b201f4325870b0a1a06740cb870507610f0e009809f00fa1c2c2868509033a065c38283c319ae192c27884f308a2343a136c09f00fa004c325870b0a1a14240ce81970e0a09b41e184031a1e106c27984518daa2be220dc07d1369100e04f807d0a1a14242f343c38a1a01f4284809f264631ec295874f0d6509b604f807d0026192c385850d033a065c382835907860ff41e5826c87ff0b4c65a43fd813e01f4009864b0e1614340ce81970e0a139413643c3813e0ed403e850d0786139457443c380fa143404f83b507962ba21dac4e926c90ec61368ae886b31d2c273852a84db1b5466f41a1898e1c54295411d89ce048a04fc09f00fa141c28697350a163404aca85ec813f027c286850700fa32c423784a50a0e01f42868cb1023a2bec04f80130d5e163c08a8bc70f9e013c6fb83731aad047603e850d0a12141c684841b002601f428685090a0e34242858d01139a273c04f811d0342114ca45855f0d2205a42828cb10f9e0d1c0279297031e2a0453081ad26fa0f0c398848d01021b446be83fd0cd9047603e850d0a0e04720d0c50d0a0e01f466c411d8796336204fc0130aee15ec2a3807d0a1a141c658858f29e2028203ec3b500fa027c1ac826d0a0e04741d48ca4823b0ed403e809f06b2141c009857b078a329203ec3b500fa)) (q (ReplayFast.packedGroup 6 0x523c4b7452f8dd2217227fc48908f60cdc19d88f308e606a427f96050e2e14bc4c2848f13e5273e3a7852e91e713fc23d848908fe276c479949d139d23ce23f88f309fe00c419a80210676048408a928321d2109c87249cf891e277a4d2c387240d253e3a1862091fb17e42fd89cf1382253a27fc47f09fd23e605e80bb158913fe23d88f9130a13fc4d2848f11f92696247848913e513fe19b847b2c0a0ce419d847303621c7c265817316762d144fa84fe91f312344d244f791f213dc4dd48fd91fa13cc4e14b4588f6581438b8337067656942394b3b88f62614247848913e613c44e14b098d161ada583c1cb02b605e2581c6c30e721baa129c2532bf52c06a4094a0836f06dc3984aff8aea56b257ec68b054d0b9e3df82e695f757d41b3837d2475105e2858509082d2be60f3856f0bae525496849a3934600a4010808e95ef093c4c14adf807615bcaa481f6925724b41a6892a93470cd419b963d12462b7c4d1903b044a3f524d1c339203e0cdc809854d0aaa17344f789a320492b7e491854d0aaa0cdc19c8223045245948ad917d0b9a45a44f789a295bb17ec2fc8ac5928a27044d6488f8ada17ac96b888e951b1c7c38a86b695131d1cb394a85a6ae24a2540c58d2cc929fe88e843724d529f64bd948f13c129ce275898e94e30cdc19c811e926f0ce419d8936949311ec88c49ff8176036e0eb80da93f7075ca3d851e9307260c4fac33506720f124f7c337067226a22e9c2470ba525960e3896513fe1b524f4c4e7131d279e19a833909ee0f224f1c73b017a0fcc2fc85b52739276683082272d6d274e4b8948f13b527364d88131137b523c4b548c99192523c46c499ba9de14624c8c99113e61d044fd49918e761cf44f845d3848a174a4c7c3390676413a4c5c5f92751261634496048ba709242e9497f866a0ce41e0491b8236196caf545d38ba6246a467c4e9135d102e248941c826b04d4205845c8ba727044c289910bf2233c05e85d313361cd40e7942712fd174e9b788cf137a26444e0898507e602f44c5898f006200a401680210ba613c419a833b2002408c2179026931727344c581d701ba1e1c43084cf2665273619c833b0da2130c2758982938f13b44d749c18c220cdc19c80cd07cd26f6467807f123526e619b83390c0a0f9a4dac6af287926be0b4946a935318141ef49a7819a4ab24cfc26703492676ac188b90206048a4c6c68b054e4854b0a498189c22bba469c4b911a525f60b1870e91ef1a0455048dda2ae0a1c87748d3803a006c0c2817089771cc425d825c913f19a435c4881855621ee2cd8695298d21461f78b6e908f482c92e844b220d20de0e684d3270520ce887843724a920b626f81cd273120a62cd8689298d0d261f48c0c850b0a141a4482783c25bb2412c2c505662cea40ac2cd1651204e88e90b505064372408c7470d75201e25884fc900b1d3c9b647f98e4e1c6435d47e1a4425acc8aa856322a51f5632f86650abd1f261fd879a8f4f1d4435947958f2a446c21f91248f2b1104225927a8f1f010c19f477d8d1211d23b4c047067d1d8e06380c107711cb63a584f10a55183e85283448bdf0fbc5ee454187ea570442f880b0a81161e3a78499293515061fa948c855b1a541564413870a183ca2843498a82455a187c4b10c8d0b7602c83330eba1d6c20994d284ef177c25b83ba84c3171cb94425d8c7e108a12dc57b0ce508d631d82058962108a101c2792e110806b3392d281e315242ac86728163089cad9400f9b8a3a6c04c8e4f001e0104a7a8e4f1eda2ec410b95b0801f3db46e28e4f0ade02c40078319063605cc18680f11ec61b8418e817717ce382ca38827b1d6903c62ec8e9a816305cc6e2800f06320c6c18686fb1ee63db42b586e11c9e3a6c05885d917cd02c6007831b063a1cb2007c0f11d6a39fc0078f631e960a4c2188f72801f1c7418e872b063202c40788eb504f2003c00a831b063a15ec31e8dc504ee393c00e83491eda3c642638f3081e3393c5d880f1042e0a7414b8f730ae6003c00a804f04f20c1c0fa87ab0f9a266407996411e9503c66e28e4f1c16011413c831f06323db49c9856f0f661ebc3bf88831d36026496c942b015902c635b8898801f3db418d80f11ee6003c75a8e7f1c323d2c21b8e0a801f3a6c2ec856d065a2ec46e280430132393c007817329b61de43bf87bf0f665364a01820325a1003e74d8dc51c9e026402185d90ada0cb46a28bb1061e08043df94d928060b6c16e8235046e080c9c98be70f661ebc3bf87fd110602c4056833f0bd6072439a9427053a003a101c1e904ba096c3d482050eb5080618d83190f5621fc968956504f21b8418640f19d36393c02484351e9639fc75a87630c5e15b41968bb103d2351418785d925a21eac3d987af0f7e1f343d4877f1106161c101899904c2004407882dd045e08046e294db001e17ba101cbb10406500c6e247638506393a396c28d0506382ca388eb4862b144ca0f423da83609da0cac23d0421037e171827681b303640ca80de82630c54098878c8e1f147ca1c84ae8e174f040ac94828e03151c2a986728ddb0fec60893328db3033431f959e8d671a2c35d466b8926148232cc5fb0e825c641fd94ee8ca712cc20e44c78ade131a31cc60d298d17f62a8855904ea58522f6c6511671179e2f385e99482) (q (ReplayFast.packedGroup 6 0xb3c12a88f31186248c481890f08ae020405081b913724d6449583ed27d24e8c3fa42538052008404583371382174c19082b9059e4d6447988c312460fb41a68081201d064e16b87db0f5905aeb3a9498817f0c440ad9568815f3d1449140a18d160aaa018c7370a3900b64e182d3130600b44e182d5059a244c176890a805b270c01887330d8a156c2a680af0cda0c4c27f8337067602fc01688cf014226dc328850902d6523c4d8867b24e2101c1da926b10921f9c291889b09ee21bc35189bf0be61684314416b814205ac4e140a1817e0284016c02d13860b5447340bf938627d405f83370676523c0b5c2c112d5058e09b809f076902fe27f849f134500c601680af13860cdc19d88ff0062523c4f089c5014227dc0c989c713d900c605789c5015e00b447f803113ee0286279897e806302bc4bd802d11fe00c44e1893f06260cdc19c85070e7a02fc4f684cf0142216c43685f302c60f7c4ea41638bfe2fe44ac40bf815e00b447f89af09da2712050c1d3115100c619c833b0d7e1b2c6ff89ec805b0aec05789c3005a27dc0ac881e805b270c057816b05760cac0ac817305b200c401683370676143c0b180bf0e761cfc4fe85d3130627bc4bf81e309ca05c44f683c1063213fc014802d014204ac129416386720cec35f86cb13da139426140bf93860c4c057816b05760cac49f833706720cec05f89d5138227bc73b895913fa19244c289ed0bf6058c4f040bf938602bc0b582bb065624fc30f89fd12fe13944f680bf0492256205fc50d02b20c4c19b833b0bfe02fc389886f0fce228c4f0948f12f6071c098461f8a1a270c18980af02d60aec195893f066e0cec2fc886f0fce25fc27289ed11460f064f0948f058225ea195c3390676133426b84dd13da0cac4fb42bb89c20aea195d46b0986069c38a853085770aec17e88a08577270c32880af0e661b1437588ad0f420564a3b896482d702bc0b586c5138905ae057816b09c227120b5c0af13860cdc19d89c50e66194437588a5115e4c4c3f993cf0ba6260c4a2824d049e23544df892911f22b7498289bd015e270c4e289b10e6619442859622815f270c0b580af049a0b444c140af82d602bc4c784cd13d213fc126893082d702bc19d929114e623bc0578a73126e06cc0a989e90626270c27f89bb11aa1cf40e6937b11f2219c0b58507066e0cec99289cc82d70cdc19c83f107c226b20b1c871114502be0578163112e22820b1c0af09ea0aec19589c3099a0f044df88ef13de26b412489450bfe02fc57b81630d961424189833706761cfc0e5816b1362523cab3896a82d71cfc451816b109d0f0605782bb09ea23bc057832b13860f042e9861e8cfb41f433ccb45210d187e39d84cd0576058c365850906260cdc19c833b15ba251427b87e7114626c4a47864912d626b40e3950289ef1cec19b833b15ba21bc33d867d137a26c21e0c4cd27821fc43d0811527110cae05789b705770cd419c84f1078102be05782bb13862bdc168892e85770cac05789f515ee270c19b833b032626c4a4782bb12d50cae4fa89ba815f270c19b833906762644401832b13e227ac0c989dd291e25d405782bb0ba6254c2ff864913a102be19b833b03262774a4789750cfa0c4c27f80af13ce23ea195c80313221b8418989c309fe0cac27b88bd13ca1ba4283861f13962704538894d11b617ec0eb83fb2e32196442d93a90b4616b443686c70d924b7a30fc5070dd20c4c2fc861f10da1b1c36483ef0bf222f4370867909fe5964430888d03b20cac9d486210b462f9a33cc3051305187e27f885b26f6279c47a44f793220c4c4e1833706761424365861f13a623f443787e70cf225c4a4789db080e13da33cc2c1138513de0d084f712fd04de20381368c3f26444e1861f0cf229c445d85f90bf6251c0c985d3057625b245dc9910c3e19e445d83ef0d96142418989c309fe064c267851910b621b433e88c50b6a23ca462c4ff133522ee5388313138613fc0c9896d0cfa02bc4f388f08cf31b2c284831313860cdc19c833b03262364464867d0cf221b442d954f07de192446b46798bf217ec46b89c11189187e0b186cb0626075c1fd8dd9138613fcb8c885b108a0fec0eb85090dc2133c38784ad081a24b445d861f0cfa21b42fc85fb139227044a4461f89fe5c64430888d10b60fec1958c0110da187ca7d86790bae2f9e2d692de925b13fcb8c886710b6075c19b833b17ce3004436867708f204ac3c680bb017a24b2600c5f90bf624b64b689c112592f9e27f971910b619f443685f90bf62f9c5fcc2bb0ba52f9e19b8339067619244a3480393220c4c4e1833706762f9c4dd89bf15ba26dc46a81930a0e133c3659333100626c25f3ca7117ce26b2374c337067619ec33e86e897cf14344c88313138613fc19b833b137626fc56e89b70326133c1f786cb136256fc401d48f10b6200c4b54bc3a56a55c25d1c67f29a52e56887843521c5270e4fa89c2968b10d48484b3b822636f24c5c3ef13152b162fd954c927f0cdc19d867b127d29f616482d5148127ce0eb937693bf4fe49e749d78bf6102a4e9c337067619ec33e89d2930b142c28489d692db0cdc19d896d291e2722464c337067623224b7c24d1305057e0af939a927f19f453e492d866e0cec49f948f129123ce19b833b125a523c48746e993ae) (ReplayFast.packedGroup 6 0x2341578907060e0c2417e82f311c624e448b88f112210abe157824f058a248a479c6d12b2523063bc94da855f0b3404681f103de0abc57e8934855f0abc0b7823304aa23040468305060624cc49c88f312550abe046890d055e245c1778910927b1a2435b490d811a243249dd4bb2b6124de3a78ac092631d04310492f81762402496c74f0f7a0f7c0d592c509320d8a495c08d11c524a627883c6918302344604923811a245a48fc7571581244e2bb86728c7301b495843e3818e5b2c1f1863907c105960b2818e921f032c019490bab124afcb9a490382b60734387490187f6075c9c0468d88e24d8c346827291ff40f490e837f24b523f68d28fe706fe466247dc5c706720e4c0b848f584025cd4aca447d88fa59da3eac04f297904de2cb970e813f027c09b402180421f52130c02104c10e4e01083928ecb00843b2416580420592475c021283123a6010972891bf00849f548c780425d0a443c0212e791b3e0108e7c8d8f0084a49460b8042182a2afc02128911576010937c8aaf0084994446f80424be215fc0210d9d0ade01092928563008494a4033804200ca017c0210abd007e017801f024902362ab81ef011a0ac489a82b704a211bc89986c70c360b544fc42b7811a155c15882d5004e07bc00f88df011201fc7e342b1811a221c2ae82b1057e0adc52082fd1329221e046855703e207bc068825108de08948399191231a46cc020827b0ade4b44a6b94b68abb155c0b78233004e07bc00f855d11d209e417e808904aa3f6c30a856f04463f7c7cc96f9272515760468977118e0bf4165895a811b155c0f8802703de007c57e82bd11d6157411188f5110e02347cc48f5804e07bc00f808d1fd923ae12688c68abb1574463c2cf12d115760f781f10aae44a42ae802f0a9e007c17e895b04fa09fc8539513226d221e2ab855d03e200bc2a781ef003e221c144828704f6464ca8990be910f15bc020895b27260c2418382fd05e61ecc3d7897911d625a44b3877f11064f3c3f487df28023a640b7823304aa185496c45578a9e007c3e785568ba7487c7ec45578a9e155c2e985cd03de5b747f545d3918e09e42a785570c2a221c2e985cf11ea23e60f881ef15f923d6463816f03fe0c2418382fd05e625e4475896912ce23c69e7815911cf1fc43d08702910f009c00f82510119174e3f081ef208a239c2e9943f01324b6444288870efe1ff43da92e527263f647e6837d0f1d231e0b781ff11d2256c47888c7058625a4181824f05de0c14475897312ce25e4479c1c90e6a0564362891a91e323a40b781ff049a25a4161895a91df08d41e548e983de07c457e8a7c91cf07bc8938ffb1f911f6e3ed83c491b72ec410f8e5a836f06d40db484989122122045c1cd011523662fd894e8cd7074c335439f8a260e7a1a7c569069d235e537964c91ab0754b9f48d1852e4e32329c6430ca5037e08180de919f1b44afc48c98ad23772077c13901dd20be24c882e8e8b1d14b73401380263802462c0131d99230e0098d74917b004c79e48bb80263ce2458c0131c8922be0098dba915b004c7a148a980263c4a451c0131e5922860098f4690e3004c77b45ff80263cca22dc5ff08b5218e0e693829093071cb04483d89b257b241ac04129c51c0e0e38702903f089cb054803a94a444a3f1c56f10691dc611387708fb70f2c27683bc8edb031c3de473f80263a4a389c0131d6508b616f822d05c11ba602194da853f208c9f4422d845a0a7a36dc21d225d1b263a486288d8f1b1c0f796e08d8f07bc10f8225225919ee8a1827d2161192626d93b68577137c9db416f82de091c0b782490a9e155c2e682ba8c3f13941de42bb85765714124854f03de007c3e797031e8a268448f88d113560fcca1f45d383de27647d38f9685cf1d3c29842bb819a1844b82409f813e228a0b1c68302c505be0b7864912ad05be2e9861f05e6250436288e902b20aec4a1873902de072c30a93cf0fe21fa43f587a10fbe222417084e11b424fec45b82e7280505be324861f0ba623a44ab816f03e20a64179894102b2042415d894303961384a7c45d38ba60c1c49d416f8c921b1c0b7830711d105be32489570c960aec4a1816f12961b2433d416f8576250c4a8864912ae192c3a1816f12821b1427089de8d9322bc3f993ce8d8f15742a786728cf7136458146498612187e49d85d385760b144a142bb857624f415e8900857707c40f78afd12aa0bf4166893a82df05bc15d455b83a612242904555804250649a1445f838e528426f87e328ea218c0a68030869b0d3440e883d07aa1c3422f454d822a046455d44ff8aea0dfcb4844f786da15c401e829d09971db454044c388c244021e0c6a70d5a1cc21dac5850ad2086c2e04369a1ce22c45248a7e867701340464335ac7a0cae19a832b06f60da4807433980421b5c36d973c866f0cdc1bb838924550cde813836f20290cd61958fff06de4002195c37707120e0c90042ed89ae138426e8d2e858307340e581c914ad0aee0f886dd05d5094e26584c50da2140a09bc683026d02be80c84352021022e26e933a805b523c24e4021866a0ce41e28020805359bc0504021804225bc1908a848043094c8cb80290042022c2a68555005a260c12785cd1fd615342aa824f0b9a00a4010808b066a0cdc057402d84a6465c01683210572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56542104125805604922afc04b0abd24d634586b492470a449c643c38d8a0f0a46bc0bd0bf2509a464c8c9029e05347d548c9ad1e3f5231cc56f03e900260048638826f002409b4555801215521e0c009078122d600497308977002425d425d80120972432c009288517c600485f0847b002411e485980125112118c009046120ae00496808ebf002477a463f801218fa398c0092e551ca600496348e470024ba0455f80124b0a2abc0091cd9151600493428a2b002443245138012506a287c009290d0406004810088fb00242af445980124c52120c00904810f3e004935e873b002445a41c38012155a0e0c009258d06f600492fe835f002495940f580121cc2076c0090385039e39995fc812b1224b61401191d21ada002c011000a02b200bc74f093220aa004c0092b1603b2004c0170aea03d402181bd2b16546c28a81c101ce03d4004952f012a005c1b3837b1dfd03d607380170a1e144c6cb93c7093a3722076c0e7002e25442148e5281cf005c21b8017008e039c07a93310ffe1ed407681bd035e377c9c98e68835f005c02380e701ea4cc43ff87b5037a4b846e193931c9903d60768f9325c23d72076c44b002d039e00b80950382144c28a836706fa0dec3198eff1b0e24d42258f0e812b0254ac58f34812b005c19e81af01ea252c214885925c232cc7044017ab1611f40d780f50e460efc00b89551ca5005e00b842b002e151423e81af01ea1c8c1df81c12b0e03b428985151e1e3cac1b78459079e32b200bc54508fa06bc07a8723077e0704ac380ed012a3c3c7c98ddf1e563d8419783cf01364f1489095751c463b0ca6280e7103600fc0f68d87002e01741ce409588fa070439493c5298a110c04a47298a8a11f40d780f50e460efc0de8f5d1e2e370c2638e4c8a8b11f4ac58f350e521514797472981da10ac7a4472388fa511c0e0458d84a2235a23ececf1dd203b4777856b1d12143c28a847d01a2298430a92d90b1a21fa23ecdad08fa3ba40de871b1c6916367448ee90bb203b4777856b03d636b40e095871d8e1c8c49187bf0f52500c2bf858d04664f5c738471ba7260104a70451184a228ca1b2c5530a961732076c3651b5a0d94076894d1be903b61b280ed029a3b62076c36508fa24d4004803f01d911f604c8e8881db4b841b28ed501da0704ac38ec7126a1d7c02e8d8703d20ccc3ad87ab119238d21b2cbc703830d9423e8d670382354a23ec3652b1635fc38d850f0a261ca423e83652b1635fc97084291af507061b281c1037a06bc4a080f488130894a824365ab16070411181bd035e03d41b2814f0812547476c83bf12a90d960d780f50a1e144427d8365035e063407a4955837a3dc478e8dc9098e3cd24a7c30709f907066af81c1029e394a0e0cd5f02924d9c6f289510382361c35794eb129d07062d0810903812506abe8d711b1a131c6bb49398f5a1d84aa244099272361c2048f34927324e44a08efe906f056c41b49538a96172a4a8ce4d278a37924a5c85912963bbc7118429278a3d824a5c859087e10ac8818df492931224b504365829e0d92391c32d065e3b1a0e0c0091b3906f613c81af01ea06f49c68948837b1c8c3af89350e5206f40e082a90c7a09e44a881af0df603d20e0c7230ebe25344a5939f12a607047074953850e0534729494b9bd20a1c713472384f206bc07a872312921bec4a5828704f602546f785772aa1252e391894b035e03d44a486fb04f2379413e8e2f0c7a254638d87290cde244c35d494b835e03d44a486fb25c209e49a086af012a0a1c13e8e4d1c5e18f4339857b15d925264a48e69051637924a4c2870512388a391c729037a07f415581e904f206bc07a871b0a1e14449e2894d1292252c35a893929d625441448f611d863c3c777833301f616342ba818d04e613f47c9862b1d561b843914951929a4f14726894f9cd210d471a494ba6ce1ca44a6871b12961adc28785131d1525360d78cb301e9252e7bb82891ca5169614e85a4929309fc13d8e68928f0acc60f494585920b145ad4941928235fc1b98f3485d70bac18649438b2a17324a0c37706de35da204c38b06e210246bf493f81ae12a249cc5130a2a0ec2391c5d925bd109e2d985b715591026ac38efe86cb35fc0a48e0e8383053c6ac41af8e4610242878513035e10cc21381c106ca51b470741c18e4606bc219840928da02520d7c72325c210240d78ed5088e07020d7c72325c210240d781c1a8da38220d7c72308124b845e38d7b1e5e370c0e0850f035e14440bb80d701ca28342678a0a8e471c6c39184cd0dfa1024287851105da24e426784d5161d24e6288850f05da2c2c26d8b04926b1abc9b340e78a26144407380ed083e3d8223ec6b71d151026183830b08fa1354204850f181e0c0c2878c9705862ea223ec4090a1e144418383031816322c1618b9c8813144426d84cf08fa10241858303192111f628985110616348a204c30b099e11f420482511269102626785110a2a24e41f884089273136c54949358a22145426d8d3307de343a499c2b9186524ae2d48c75059a2f6a491c62d0c5e3b548908eb0922f0d141a180190a8e0d8236cc6110a2a0c7c36c49118cb61384375490d8cc21ada46dcf1f11b519863348661005d241e244848f174d238eac493628d1b534c1148bc282771a3409d8472855f) (ReplayFast.packedGroup 6 0x1db240aca7d0b5220545b449478e46251a684c0491a1133b62dc8ced1931346e6768b669a2f58b468ac27701e925964b28c248d8f1a2c3634d13859e31ca688d2d3061e523a282d6bd05aa1412687c5510a921732686d56f1ef6237a241c48313bf0b3c4ef4d0b8382254c31b40478086011a684c041008a4132586cb0d0b6e2aa2683c807079530c66188ca48c3f187c1e549538aa6254a682cb4105722d7a681c5692b3134060508b11a5ee5b02213c427162216e45554cff8aa61092367c6cf07c933f65c18a1f07f62e02679cb6d195216d46534cf180863a9a677cbc32d8933b62db85b316d10ab69658647055933aeb21803f20d121de43b92ab1cd50ce63a68338927f0dfc49f490389a6240a05fc1cb017d2546249895099d315bcab247338e761cca673c1cd243133961f993b499c30944157488f89620efc2a483bb00561b562a58422879f07f41e744a9838e1b5201ec03d095102fe28480be8a87176444742dd8a860b7204ec1eb01391b1eb0986c699bb0b5452d461f8c3e0f1265fc251055e32fa06fc0df053133661648be299af33545f182c916c9335616282cf1665333e66a8cce94ff29fc0f782a499ab0b3c16a8c94999f2d941698ba6998b251459548dfac26237a23ac63f08e91b5e36b82b9058a2f3a081c10301d9330e207942325b524362e2874d04c22432660c74d0d690ac61588474997f15745374cbb89b6137457a452f8e6e14bc28f4cb9a7b256540b64315862a03d265ac6072d910ede05183b6996701ac1084cb18e6250f2657c2c305a22902656c3712031327e0ed80e49923542c96c4c8b9762087410b8d5a990f088c99b837f190b0dcc8a54c7b9fc2085c7e64c7980963ca262dd4e525a1316611182171fcd315e30086030cc255ea24dc695093531560fe820f079f2ec41e74c53a98a0f2a57cc13713e9238e1988af8855b238c1564b718726151204fcb51167a2dcc04f8b70989f0de47e84c4396f62dd426f8aa2988307840724c3f88420da22c4c589045530ee41486b4984b2dac15e8c24987342ec94b4c3396ca0ae45a349a181be26820a1c45902852bee26e84db155d26965d782d316d525564aa89a515f648141b8921a934b5b6c1b789a4808f011c8254c2d843e08948954c27842e46d2474c8e90671307e27e83ca983b1c743978628983743448f0844923bd2c2e2678b0a98331c5c82d4c11978e1ad25c8cb9105a62d7a604c5470aa619b2603c38b1f9d30161b883731fb12bb6576915922d20ddc7e84be786fe2f9a600d00b209210d481a4bf99fce0dbc7f14be78aea0864abf4bc385aa0b3c6344b8f91322d36aca84a0968b54fc8694af7ad362db2576d64707120dbc7e74693863a00bc34985132c292b76317917095772d6cb3b8b7495332fc46118bd889072dd42418b7095272e04b3b8b5c950f2f6cb3b8bfa950b45f41148fd49383008c869499b9382266c144910e94ff1a4c1544a738872480a538c46b01e929be2f0802e8e7b006486947338e7a1ccc69c4a498ae215d4b4491888d23164c89f41bd863603d40de869088ef1cac0dd847691ff23fc524900b06f640aa524c38307124842506c71f1419285e26f965a842b485435a868b042928362f0869294171b74ac648039006572cae9915c93fb0acc50b49f98c7e4d6a1d6c3ad0f7927de3a8893493eb00241b149f180d6083237cc6f30df127be38f82e5055127b633086b493d7019c10949e980120d7a4f3c2b9142d259615c8b4c928f0f3c109413ba5f604ea36bc94717c51a4636b802e862b0c54348802e9027204c4b2914522fd2796225909c93c31294b9d849c93bf122423f8c8693bb133c26d8c9089f713ec7e1814d2079276e21b844b21312766080935a93ab413482f843520a91be637c80f4900f140c40383c486c304dc1b046938d261a3c01749d38bbe03d24e8d38b0cd527363ca921c9397420c83e836b2119272632286de938f119c07a49a1934203b24e2d5c723a9270e47486b489f7053c0a4911a84a7094c27d43e9a4fa0fa452847158e3e1c5435a49c1933642c24dfca790ca229ea0a1c14301d926f647481c293770fdc5f149b980be57524dbc1150232280a4d8c9b120de158c83649b18ad215bc85149afa6a252da4d6d065227600fca5b4995ab0609c409c899493571d1c15fc2bf0df9268e39285e093230fd44c849a181fe050a4cdc287051645c24cac0a1055616442e4499187d230fa4c7c573008a36ca4c2c1770ade56624c1d4d712f125fe97683a092f715bc2b99124832301040c889798082103a09fc689027d25de2eb845492eb317c1f98c66882352dc208877891f759b451e42738a2609ca1f7c1e703d244b2013c025004e008c2e288fa86930fbc4ba83eb069125d61f78c0507ea300a260c4c112e125ce31295ee92e3177c1de44bf897e06da4b7ca1d07e22dba4b6d669149925ae4b58d1507da2a624b5c3f7150d25a61c984c886730c6c19c80f492cf026c38d496590260a3414091f892b70a1c13d90da92b345ac0bb906487df2fcc5f683ef17e1255eb1483ed07ee2e324aad2852be925460e980850a8125361bf931e90a325344a88a1d16ea369c428495187ea0fac5118da7171925365bb8ba5144a0fa46d38b8e81cf138407345a584fe1692035c06b00ce03b249fc03d127d252e07180ec9283)) (q (ReplayFast.packedGroup 6 0x70e24f862500da093c18381c31621255eaca849c9227176431b41c38b8e094415785c50e9a1aa407a83930386307a486cfbd089640fa47fc9e520ad23de4b68c648efb255c4b7433fa5ae0cfa3b2cc7105a633d224fc069049e127caca889889f723dc5a7446ba63e31ea08ec47b00d103be124958880d301a46b88069049e092444c8cef04d232f46a8406981de171c2e2846b0f9e006408e806889072bf46c0406988d601b407785c70f9e013c01a801d0ea609441578615049e4b140d480a11b02305c13c890d0baa1564aed81df00d22bb423ac63709f511ae23580ef0b8a01b4124824f2b12222c19a868b2c2a331414994a288d703bc0368753049e4b140d480a1182e0cd40348b10823b092410840698ea614ac272811d258a06b431285c50b8e094415780690efa243448994a2823b1d4c96281ad035606a431285c704a20abc344882f023a11d42ee87bd2e2103be03687530492093c9b6846b0126120c0278121004a4f44077889889070924127889904d2185465e848288eb1a44017876508e911ae0368753258a06a42958625049e0944235857926fe22642bc82af05565ad41df8a0c8c6f15bcaa492d088d7093c12486372b1211aa31bc24f00da092444c82690ea64b140d482a5187e01b4127881511321d4c96281a92c0218dc39696b491fb18fc20e46638e6218da238c2cf19b90b2e00e95da858f2cb45a98aa5170e1e6c5c0429580320d8a09fc2cb16b62cac1638b7880db093c124813f2d6a171c2e28343052a11c419a958906c601b46804471827e093c57b429584d22c4209fc6250c4e093c1248615027e53ac33185c508e223f419a8c17198a1a2cb0a82950d6d23f600785c50b8e53ac12882af0c2a56243be83390d6e386439889130db62bf44438279182e175447f94d12b2111c630a8249049e189c09f94eb0cc6189412882af08e256243be83390d6e386457e848d182d11c619a89492e2a06ec08ec5c50b8e18943138251055e0474238477d8b8a0944157868900d20982331d6210907120c2a3889919de205414d826911fe0cd4ac8827906c6562462c94d100a623f431c853b2545120e2e7859308d70cd4677439f8ade25fc0fb413f8c4a189c127824904a20abc6b285791b0617146c28d650af2360c3e78019003a04fc12493d10b8a1894313824f04a20abc1cf811d012a003c2358913161235fa235c5590b8a18943138251055e11ac35b854507260c1c2ee866288d71a9434595da823b5c540dd811c873f093c64586db2d3204742418aed0712085c5fc411d8ab217143138251055e1a24b8a95c9023a17740d88968827f1714312862704a20abc1b1839f21a604fc34487bd110e1adc0df8730827f1714312813f134611aa08ec689023a5724259854488d71714312813f00d2434c23587bd03721df2034c363076201a41d587bc9b0735942bc824f04a2185402d937f2c421b6c6678cef16e22bb41fb902524b647442ec8ade9acb1894313824f049209441578d830b8e17141e28d651b0b24343498d809acb177c09f87231ac904fe1d583af06ba5c4409f439f8b8a0944157836321a61a241d586b7073e221a6c1d621001e22646778269066a164c1b185cf004a15dc4fc83689b032f246bfc825298535f6b7a83b09af70b3c16a8c809af315bc96c4471805e1d9431f8470984b0a5c9a04965984a0b3c4b24d77891e2de2659c3cf196503160f080c49ad35cd46b44d758ea64f4a6b8c7f91a3125be4b78b74995f1c7c3428cbe93eb164c4fa42cb995e31a41658bd88c2703d42ab86128d031a046734d6f87ca032c9e84d69ab2a0d74993859b0555359e3088d669aa358ec6a8903b06fa40126a8c38b06fe486a542ca85044a35426b3c0cd04852dc651382d3143511ae312862704a20abc12e846b16e1125624a8ca49033006440c4d65866a305a6afd615111535766ae8fd7042e3fa26aec223043a44c26acc5770b9525064a08e7a9aaf05c400449e380fe073c4f14d5389a2527c480885b033621149cd4d51844640ea5e4c2c9059e0af45e44cd999aa336236dcc590db534d610b8fac979704e4050406b80d64f422fed3d1004a17f2489c6ab0d4a244a41bc115106d2cf65e582c91679167653e8d3488e74b2c946847108e616748a0491383861cc44894d498bf64ea269acd3516f12cf61598b3c8db71b6c7ea4bcb97960af45954d4781fe09d26a2cba707f6289a585c2ed09b62c2a6a1c3cb078a12dc4b84d0798d216d4633418b83160d8a663cc6b18ca13446314a6f899e136c66347db8fb6341a331c3c709fa198c3778a6e9a735a9c8a745018a4634e42804add95ba450a6a0d167086a45c269fc0f3008214d20c5d33d026d06160c5818501d934f618e80ff28e5040e13a961b0ebd03fe07f81029a730e4c07a46b38e9e1aca68dc72b0e3a1ad2676cced1a3534d61668b2a904b0b244124d338ad2505c0fb4d31859234c2102d3e10ab20812698c2cf17b533ce5208cf3165616d45f94cf38b725c1a299c53319e534be3a386b49a5b139481049d38ce6586c39845dd8bba274a695ca15166a0fec5994d2996da2e0c1fa8b809a4f25c498c87229a4b5b4c6d34d238962107a4d7c5d9135d3486b4b8b6c9a3f484cb3e91709863336c61843b5876a10062b48400998b33144a282cf17b1347631994c70c1a) (q (ReplayFast.packedGroup 6 0xa6c0688279106b34e44ea90c525a2085c3d58835253a2a048658a7323852c0658093ce832734e486292d1042e064a6e7cc45009603841f282512bde37362bb83652dbe576c61e4c45a98a03841f283cb04a257bc2bb83650e5e5224071808f00c211640c1858f01be30f61268d80985f224c46c4c2983a60744638499184a2560415c8c2f132230a2617c2510572311461e8c2e92cf490c8b4908912ce496a6e4c29d0a692f3615c82c51799260e4c195b08203040411a44c9834e13226e3d0311f5e3e926e2c4a52075370e2bc880097f72fec1fa8bfc8b6b42348b685b524c937062cb968c995b37041c58cac9b8348fc1b990469a0340b49338379246133de67b8d009b7b11944ec4dbb8b0a082a4b8c8f312e21bf24a9c9532879360e5fd8d83276e2f6a539c44b14e530fe61f82989b6f15bc59b95b09b671ae440886729b6304dc1b14dad8856400a6d5c3110e864e92572c09b074916d64b39244884f109c5518ae50b6a2b8a576c21710052926524931c85db0bb45764da99652308c5994da18af654026ced62f2bdd366e26e88629b2f2f946118c0c99970db4878495b8312532419a467b92b619ea664cb751992332a6cac21723350ede25c83b6987b0fac61e4d0799da341a664c5b90b6a33226c7c3f524b1363630b95b4996f07440e78a56942f285cb19413ba6c604ea139ccb704e5362e84f8fa5044e41aa6c3cb6b0d862d8a57dcfaf205d268e57d89a31751361622084291c091a863508dfc9b072fec26d8bfe882b10543c74d7f843e45b2585c2cf2d8d08a61149029044a3f42114c229044645b24fac9f5208208947eb49edab12009a474c5c711d123e647c89ec897712ec99b47338a2e1cca034c74f00d1130605184c0845b1c1c11649958c7a265249dc56f127523a63a688e893a3124c4e849ed8d1627b2576cb0b15d935962fa85f70f512246448854b26b9355e82c90a10872424a66fc14d029e3ee20dbc611019a06da347c5530d1e585218ac7170629105602184148d3f1a7cb2e44f7843a13da34fc69f0d42499a5a3cb472085059e67d83f319bd02960b380a49977592c52743e18f7a0f843068362870f32ec1c38bf299ef33dc224843122092dc6031833a947f4afcac48b70946f28dcb8095a8946f28dc1f58a3e9aa33d5c828838b02fd345668a8d3b807e01148324d15a16201048294d0199ee493c21c910899ef443c92a843324c5224695d8169112133d68119167244e0ffc9284cdd803a4da2666ce5502ee3782487c90f07c932ee65d8a3f07ee303265dc3f907ea28f265bc31b04dd32be24995f2875b00cc48783ac83eb18bc1418d9f03e927a677189e8801300241af4c85a1c6442c1c28fb898f7035cacd4c59835614c260fd03f086a40ba259c63f096530762918d148307060c40c4b7187c20f7c06596b091234d7495d855312d106266a8818911220e041c69000912306249078383205106de17481b701d90a7e14f8890963b28745bb83fb16e929c61fb83f514491cce39987370e8234ea487c0c9121d28ce53b9287194d27962fd85f9163920ae32989e515f212d4415438794660fec5f8418987120dec1c39008830706240c180ec824b006c09244b3a6e212cc5388b7098035bec9684bf981ae356a5c3d25724ba111490542e981da0ba46a3435f89320d7a5b8c63f26b92d1eb5c900308624032587c5b5260d2c269279263086a4832582c16909892bb658784d516092b868ab900d0432467256dc0192d6128360219064862b1c7c393872b06290cfe19f85ea93eb088c114918093cf5b4490b9115086a43aa4edc625067117b610185ed148127564ea89db20fe42024f2c1b3037e2be24ddcae107e22b6a4d1c4e11551260650f83f71701062e0c58023004a355a4b2cb8709c22a924a6ca5d09be2812394ccbb130233da35dc59308a102be0578d888c7314dc9768638897712ec6428fcc89770d9c1bf8fce823b03ec3af406d849e5ad2034c6892b5d009e013806d0ea601a435d8499023a1d4c12882af049e25946624139849e33ba08ed679259a30743948f44804f01b435d8069049e009c08e831d162104763a9811d0b8a1aa431281390b8e0c2412882af060e140208ec53103523402013c24f0d7601a435482510c4a04e413c8615004e0c7400a95391916305c08e80811b12356c057c9131ac5009e03686bb00d2093c1e5852509ca1aa412882af0c4a0f14a1b85c508a204e42e3824904f212643a986150a8a177447e8693182e009c057811d010230042358fcd09763fc2235c46b086a408c1b3901088d725b481640afad3225342358367015d009e2e28363004e27d209ccd81063a2bf4050813903851aee1278899169a01a2238c47116e112ee7cd8912893f118c25d432d86ce3ed2036c32d134601b424f874d0d7503fe4dd8a30819f009406780fe85672d1c1598b329347093c6c046bb8d16565424e86ba92ff1bc41e0496f830a140a4b2cc570c51255e04081d726ee19aa499c93318e11a1e65b8a6d07e2333227dc687195d0cb6036849f03d309441578c571a31070e3a68251055e0ce43af411d93ce286a036c06d12ae093c6c0824f093e189412882af00da1aa419c811d0612070c4b2824f04f200541968bb103d2322c61983072c6213ec26683cb162113ee30a8c2309f600c24b6c3672031) (ReplayFast.packedGroup 6 0x54547c245c38d8e170a110c2210f6e54422e5c5cb17d20c2c55b45cb86120c1c17e8ad68b934b6c04d94dc8b3f1aa44ed452d8e024852287c041296d13fe02094e12b610ad6020821b076909ae08a8119153d06be09993aa82430b4c5a740f98612205207bc26b0d1d029609981c709ae184c08a8622806744e401990cd09fe46ec15a918b1c5605247f94033856a462c068852d239200cc7f980a504f21722052c4ff2376013c15a918b01a23a34a428093256e03e407b81db0a1e46dc771827b0ee246fc2cf9626806713fc8dd804f056a462c0f78e8d00c6038c07081af0066029409045c98ee216ec8df452d89fe46ec15a918b04a230fa27fc2b523160944746833d0aea41dc8e284ff0f1e1ffc3da85c91fe614b48e48a3f1a62088c3e98d0b2696433421291cc8a5b17247f991c520ee15d427f878f0ffe1ed406882271c3e4c5c13c800b0a5a05cc0898093219917268e290770aea13fc3c787ff0f6a05b48e480e101c63a3411287d31ad6433413c885889ff0dfc1be8ff302da472215ac2b502da472410d8b4b237659848e242b59fe600ec02b80d1043207f48e282b523921724043876f253a094427f91cd0aee1ddc2e5857f04160a6c23b4777a38a0ad48e481fd09fe4734357814f238d1726128837f07120dcc8dd91c7237e15e42c985c90d5e13fc8e642b5843200ec02b80d10b0a15a41c59691010e1dbc3bb929d10fa544415a85c0969705b48e4821b238a0ca48df90771696472a698c16d217603140f0806a903f17449bf80268a7f01041448225106a14fc5fa44ff81a20a242b9918b2d2213fc40f91c889ff03448c5828902924334a7591bb09fe4712685c57300760a2411181f8903f0e2c8e24089a29202248c991f71a1647f46988ffd0716015c83d80d7103d34c66988d0b23fa47dc6c3837d06e2479c74391e89b0f45246c380892326342c8fe85852292086c2b491f723fe186c6fc4d87808241ea698cd0b23fa47dc69891e90112464c8a4821b20f62d2c8ff4d319b0e34c48f34d87a29247dc68591fd0112464c10d96609a6347dc68591fd1a620e2c1948ffc90f721ec1534d318652452406880892326342c8fe96a31ff92f9e06b8be69a1702248c98d0b1ffa452410c91f71a62479c1bf967c9a6353ac6c34d0b9a1602248c99149042e361c0b691492cfa012c8fb83671a61361e6c38d9f1ff9361e87091f70112464c8a482191b9e374c044919300ae452410c90e123ee361c6e691ec9b0f02248c991490432361c8fb4dd38112464c8a4821921c247dca738dcfa3ce0dfc08c951c9b9b41ec06b810a9b0f0efc83d91ff23f6035c4c2410b866201140f3809b12f21de43bf875b0f66042a6c2c05906da5d2a044c0891ffa41ec6c28dcd23f936168a480891ffa361471d87ab23fe1efc6c3907a811347fc6c2824700c646e411980892292012c83d90e1050e4caa6c2cdcf23fa374c6c291fe9ba7373c8fe9149044a15a4ac4907b23d2549c3d687612a8a0dc48fb49398ad2089c71d8379127134be3458d2e9b9f41ec9ec8ffd1b9b45248ff856f1b9a4f44ac4805323d2088c8fb80d706e64bc26e6d1ff046646e48c291f69b7b1dfc972477381ae4cb43b9974a807b4c5c005803c9b3f05b40484d878466500c8dc4d858c3647da698d40d23d1342ea6291e6929703844a5482dab6211543d6853b2a552026362882c88df03d41e0944108dd0d4e404835299735654ac4820086af1d741ab4c538122009a622c081143d0a561a183450a8e0a5261fc5791285271e51a82c5149d269e4d38d670c22271c8804a899b7a03b2539c7150df925d602094f72a4d1f8e3f18ce8906b15cc1448d9f03f1201ea6d94232ac91f6e30d837d067d184e0ad92f28bcf25d4526455f84a202421adc861033e4eca1a6c0bd251e0d343c142b7856e1d0485642b7974a1cec5d341939a860f1498480f482db0adc0c9952f02da0d6c047804b04a23734b7544ebabb6360215bc193048e32e20c9c193056e12c612696b4856f064c15b868b09610ade12393d9056e13ac0c994c50d6e1d4458881bb04d20a9c1488c3e89d7091c2bb819304a213acb5a85e70b960c0460444eb8d4a064c9ec824d162206ec14982a68963093458844798bba184a23bc24d11310ade12881930ba21abca628a49048e4f6412683652ade5b7cb6e847704f22c4414d959501420adc01a804b01a24d6c41a4477832609340ddcd3116ba0b14596419384a2064c23b85d10d5e1ac40dd94c5078a23cc25841bb88ee09442e886a91a1e55bc0c994c51a86187c3ed849d08f206ec2f882471b3911dea6283c5032611dc258c251188911dea6283c5075e201c62984eb08ee064c12882472dae342c62984b10abe53141b442eb85320baa403cc53298a12dc1e244838906205223bc55f298a1c74a4d8a73060e11dc0078e8b001e00543958a890796201c6c2455f8abe012cb6f830702413116ab78d0f0779157ea6280e301c229cc2af818d079529ce18c831d1b01109646883ca808f34240234193988a012c01a94c501c20f9412895ef0aee15841b296df0ba21cbc38c872729124f64b3880e30d6e373c14d959515fa29cc6a38d8705ee064c21282c501a220d26c3d3f10939064eb388697049a1094128819305922dac5b18b671542361c39a81c702b6246a539d595084a)))) (q (q (ReplayFast.packedGroup 6 0x539c00240af800a539caa9831b04560f1c30a81ad041606d40c7871d0a6208140ff9281055e0014392872f037e0c64645877d07ca0eac2c9805b17da0c3413c8661015e0bac73f825f12263e3c7ac84391c35097e0a48dea845707fc18f83191e82095430a820b176208146b982191b7256c43d78883007615bc002822b29ce00141df92db1e2108ae6dc95b10f661dfc79b8e90841753ac0024207877e539a0ffc20503fe390a102d4c5000907fe0df872f03fe1ef40028579176206b40da950129ce36645fc8d5b1c52378494083bf00ae54d40c78ccd117e10420ffc0050af22ec418e831f298a1f3c6cc8bf91ab6006402b90d31c6e0dcc5168a4503fe1dcc7144015850e3552007c3bf04090016002800f1ba200140078edf1cb6005402182071c2a555c75d88db04f62bfc3d587b30f5e1efc3bf88831f0a5474751959b0eee536a103c0150086003c0028e5b1a962ec47c2862308963e24aad8ebb050203ac29c8637088e2fd43d587350f9a099446d9347053a2294103826304be17ec3188a66801f001446d8bb10b0a00542b3831d063e0c649bc9509104a360468d820b0086003c42696ad0f5a0df43b085bd0c2a0954068822a801f005413c820b00862ec42c286a1001e159c14b82931bc238b414e85710a7a38dc1b584ca8a7b005429e84a08ae32ec42c280150d2e13dc1be8e428a7b118421b8e4884172ec42c280152ab216246cc8049109a1eac6ed8da5253a0a7410544f78ace514a115ce432b363a420fec25118a5001600a85710aea012411581fd0d7a322c0fb87af11061ecc3bf87ab0f9a1efc35d95570212168427b967d0a7a00146b186e9296e1dde0e4877a800b00542ba804903ee1eccb3e877f0f561f3494e80048a7b15d402481f70f661dfc74187770dd20724a5b4005976209ec14e94790a7a098c040800489ef555c00a8bb10b12376c6a78da5087e169427b800f088a36fc6d78dcb031b53340c688188ef74b64a0194d90dd255942708735270e5244a5647778aea01240fb87b30efe1eac3df8e8312765364b0786e88d7b0c7c18c816d04a91aee00a8571176237546c48be71e8107f66cf8bb103fa009a2b8cd9f191608ac00a8d9917f2356c71486bb013215c449f8e428d77010c5d8831b1ab638a47328057013252dc70c87790ef638b435e8777029e3614724800f1c6e08d631d94ce845700545d881fd0456011c6be8d5f2aa618540138d930d7636547488deb050e111c26384371d3e3a3466e82351d2d1aee00a8bb11e82386c10b82872a3a0d9c64286bb1e0d36566e38bb09b2700547218de11c52397c2ec833f06ce321422885931c6d35f600a8d7d02da554c30a8d931bc2112c7324d93802a08ac5d88d931b2a371e2ec821708a936566f5844b1d51364e7c7844b1c352fe65fc8e429afb2ec40fe80272a79357e0b6931080d753f40354d538b2a357a0f7c1ef0aba181c3478cb49a4b1184a9d4d0bab123492665c63d04b50ac618a82b099230214b964c85802a11040074535990a44f4642838b1a150cb6196837f19950cb61968fb88073324485880391fa108ee2fd823a841714d4006820a840b223c400801b003a0812680c5031b261be23bbc3330eed32fe2b692da8c27135c30942e98e4a0ba265bc57916890fc63a583f08063136c018419580ce0652023c33d008d32b60e98cb68a0314042814c4f87f6354a2fec5fd111526562bb8994893f127c4fc433f8ada0cfa0fac57303e9307eb2b8c1e85d3191417444d18b2635f2255c6c309a212aa5f6c0212e390ebe01783af197d14466b4936287e31b44b2a434997e22fb41a483f10a2100c60e984890061301e027929a980b32b468045d38ba6313c6028c06989f313c8ac4d579aae365410d843321313656218844920a9361e2188fba9ad745cc6b590bd086645e26b5c431089242ca698c251049a34c4ac0489f913e1f3a698c2511a620b3cb5f4d3184a20934ac082cf1a625a7c1288ba49a6309441fa8e729a173f041be8fb2992300ec0228fb89697175caba971f25720fe496a4a7198ca0fec63349db9b2a454a43ec87d22da159c8a6487d8ad215d490747db8fb61d0c39c8cfa8fb731cc39a8c76867729c458e421ba21e42f43ed8fc5043643bc4ed833a8fb7449410d90ef0ada367c89190bd00922d2c3ed433b844659f201ec3850ace00f210dd10f043615e419d887d2dd643ea43ecc910436367c7e285790676087443e4c918436367c7e2905f06e601643b990d490fb250c864421ba0be4494891887d1f8a42f40268c9104363dec8644c91a246443c30d90bd08aa2d2e2ec90d490fb4494891905f217a089c71d87ad0ec2443c200c38b11f50dc62b68c908677435489285d906e20cec7e2861515be42f21b8c33b1f8a088c85e433ba17a367c891833b00c6432403290fb0c2a10041b8910e8803086c2b4845310fa1ed4a93905e867709445a590fb067610025a5c25116960cec8774b4b9696443c4ed967d21792d2e6cf9123217a086c07790c8880342f487780491b3e448c2b4861516961004b224b4ba17a367c112912293b70dfc1be8fc51b3e448a47dc5690c364af422a485984f602223e9c4992e291ede6e3926d06f248d23c7c8fb07da0fdc601477783da54a23b8c13d05491dbe3a686b688df1c5c38f872708dd1b1e3708ce88c47) (ReplayFast.packedGroup 6 0x252c454830f1a461c4c230828310e2251c9ba494b8a1a14fa42ac8571146003c42a88a89293252421f88c49293215c451800f115222c442ac50d2aea206c3da878110ae228c0208fa92726379c42a801290af10d44628857115210c445d83bf0c1d215e286853f1161215613c8173180d14feaba881b0f6a15ac42a45098d3a14fa271c0fd0a12141c547944b02e609e42718857272524fe49f93308a7312d429c494786d60db445e8d9f118524fe9718d4c90af1ed442b493ba89a230a494c49914e922e6aba92a7197d1e1638f82e9055117be04084010f0a0542251c30304a9039612680e5060e06ea20cc2511a250616b3b8c7281cb1064072816d04a206142828bc30b6e17bcaca88b9199e128c7458d8e91731284b7f45ef81ca06145e182510a0a16dc0b68f7b009a0f2c2798ccf094a58846c7418581ca10643458d0d009a17bc0b683cb060e0614aca849d13be46c20c2ccc50d16343402680e102da06140a09101093a25522f7c74f2c0d0396072824d08330c1c5e440e5849a24a41239589060e29f4345893b01ca06940dc8c41083103964948247060e29f434588b91276380c17b81db04a2039439289b3032a30e411485471b661334279847b19b2308c16485ef1b2d03960ed8553032a039249dc1db04a201ac6a983652aed22e6123892903b622e485d806a91730bdc1838a7d0d1624a41239589193e06e415488b908de331220cc41904d2277c54240338132026c019441983b612741ed948f083205a429c4929860e00a453e48fd8aee54da46dc2cf18d51dbe12882cf184109be1378d6104e11b367a2846f0a6f56141a2446f9e8a183cb6644518d3a547c1a742778e4209dc3de4411833e10021ffc3650d0a1dba105c065121d07ce4a9862512a6069e3a4820a827f069c2e741238e5a04fc091874b08a2069e378855682470c2409f841127e20abc278874b03e61f3c00d801d00d254ec396846f1252177429881a702460ef4463873c857f15bc59b81f683e713c409f874b082214ac29881a927e2578c157846f0ce218f41548bd0827f0c24278813f0e9610443e7801b27e20abc37e82bf0d9a164c49d8971078d04fe17c813f002e13c427a809308220d1c3e7801d07e2251c47b8d570e964fc471f862319ee035c1ff8d5111b504fe27884f5012610443e7801d07e2251c6b5834711ee00d4af186e1127e290409f808503e623f43d78883022a086c4bd8537222e10c488f49478e9655cc12e493f88221f3c00e834709ea4fc4af1965f09e21d2c29881a7127e23cc71f825c927f024c6b58d5711ee048c67b80d7136e086c32b82831422292c9808a909277316436742df82b20b7a47ec2d30b9523de99f821b1b0e3efa208c57b061215e43a584f114e6578c40a43ff9aae035c208417f9eae05fc1ff90168a6f559429b85b31835236e4db8a3914763a5450148bf95da468245acc2d13b522964528217044a46a2452cd7f2259219639a891a800b0014680446f800a11ba004c00500112136002894a832700140c9482b800a269a412c0051b6104060028100836f00140db477b800a27a23bbc0051055060e00281828ee7001460e44b3800a12ca3afc00512dd127e002849e823b001408e473d800a25fa398c00511f9062e002818a8cc70014331472f800a32ca395c00513f11c960028d468a0300142804185800a061238ec00513b1177600285dc8df3001468b46e9800a251a35ec0051341050e00281428d77001457c46a1800a1be21b0c00506c11a6600289f08cf700144de4137800a04da2aac0050aa90f0600283c08c7f001445a425d800a0972318c00510c917c600285f0847b001411e4623800a1d7a2c6c0050c7d162e00287308aaf00142ab4545800a151228ac0050a29144e002851288fb001423e4459800a11620e0c005038103d600280f481db00140764589847e5b4a2b8c48d129114f61fd96768a73001454444d194362d6c1f68b5e87d313441f488f689a323dc1fb927c89970bbc5a84427884e0c0cb62442789960cecb628b7916ee2dec66487330a0e109c621940710b6217444482ef16a20c4c36294b30dd61a646c644cb849a5b1224ac4df039a501c987940a840b111c1024479a6b60014b0d863e82070a2410d40cf800a040c01580ce8823024c4db8a63140e3a545324401839e4fda19dcb1d0676288c1fc8ba4876b0014358847886e3337cb1c431f9a0e33b45ad431d80fe2d7218dc58d1861070e002862503850c660e981c715dd0bae5e6858a858f17e463642819336537c33d426599fa0b1a131c00513a5097e6578494845710fc220821a84431814a448d6e84331004a0a95b0841700146584205888a086a0ffc36d2c7d06fe0218370836b15e4b7541ad8c0a13444d440158b0a0882002c015000a1cbc38e872b2a123044aa14127807608641c683b4821754042a594ce815f029c3ad4015840a4c44102800503fe08ac10580af0216353c6c481ad077e35b400a84c6821702bc0028207021600142bc872f037e1ef40938b451b5d049e0df872f04561ef40858db503fe2ec410c8373024d042e0ff810b0ade2ec410c8057015e08141059281045600142bc872f037e035cad881ad25e243e41df83730f9e1ef439e8ef0821737545d881ff0432015c057820b0456001406b81ad077e386c0858f22835b)) (q (ReplayFast.packedGroup 6 0x19bcaf4821a871715e49bf41818302061c0764379ae5a324462243638862593a146c5cd267a155a088c0852e7102be01f8111015d059ea2394e7000a077c1a2846f0686301400e85490a964d6c211846502ce0a34b3c86052eae1452146ca770fa60fc41468651137e0a561fc8cf8851b26fc1fc8cfa82cf00749ad84650846006c18d83b90fa60fc41468a6b0ca2059a146c01d084659e46ba962b051a149429c428d89924ffa138c60b1029094e07a82e50c450866138927508924452055c37906e6442a002d4e7052a0864a23860f122e49cc05580050c0a59e428a40aba06a425cb65828d24a5001614a81df04320d8c307927729ce49cca2390352de2445c8bb8f8b0f661dfc84b8917068a00d48ee8099071603440558173000a42ec12986111b810e2e519925286c75bc414a821903be0d8c30792770892445a1b1c2950432183c937429588c20a5210cc2190c1e0d0c2a3834500320d8c230916703be08643078917079a0d0c2a3834500320d8c230925508ce55e400d96f1210e14fc9208e6f07ae33dc3b986a10ebd0a361c580d714bd05960ed81648433077c1a183450c1e5bc4a7394472502151c2b0801906c611841ec828d0e560862146d0671fa645d406b861b194e094452f42198c7608647d095b1282a23ea10cc61b0432426482a8f8b051a1eb43b085bf0a76534231dd0950c7640ca1ecc34500320d0c2a3836308c25bc4a23928129ce183c0ef87130e560f64388472b8e56089c30d8fbb050e244c7fb472ba12a4454819927501ae0a3438d809923b50f6630794e7288e0d1400c83430a8e0d8c230871308ce55e448b801b0ac25bc494083d9212a40cc63d91da87b30f341c5861b1f423eec1438b4b0c72407437083d707b21dcc3af47139fa60e2c8ba47118e224454936844924e91c461c5861b20620e7c81b46f78e661482059c29101651b36144885882cf059c53d44b58d9a3d1423783450686223c25a801d0a9657da37ac3c50601106e20d92d8840709e433782030126086a377c10326c23eaa218c43106fe25b231dc0d70ade549c97887b3001636f2165c2510af2314a107c307041e093c40a420f8c4a189c12882af0b8a171c1658339060e092431d820f0c7f189412882af0672189c31f8bcb038518ee12782492c2a360231acb0b18650b2e12880910b8e189c38f868b0d0a1a9412782491b02315401387cf29d60b2a305cd2f1b01153609995cc869b1bbc37a80f4863304cc0e7808106990c063c9854d0c6a2bc4180860b0c750c06180851706321bdc2a68aa50c6a2bc43a095c1049a0914504940515691bde24483008c6b093c2a6430195e62bbc180863504a2282456c8081039e11ec24c8aeb02660d3457486f729ce07f4382d10104411bde1288a09039e2b64040847b09322bac099834d15d21d3c96646938b0a1142065c7bd019624b2338c8eb0be10d361f6834c8c6b4c8c2a6430195e20c042a6cacb059e2a92180caa5049a18d457a83010a9a024c504860b00fe02447dc46358c6a18ee1268a088c6b2a9439a8ad9039e5c4c1228ab48c170fe456c45ff8842565497d455d843e44da283c11502322ae21b3c803116a22941128367117d060e2eb833103ee0afcace87aa80bf017c030818285c3216c43087df0f0e529c17040adac4a24c2019c0d1006602b20c2d6870309083e10785fd0d2512fe35a8715093f1a2c62a4463978e1ae21bbc3771f3e0dbc7ce437787120ddc8414433a16a112c8bf410784a20abc08396030c020d22218d21324120dcc80642f585320bd411e4349893e1cac12e896908c612fa138c4310866086a081c287020507c63c78348834f069c337402b85260c140dd802b0df60f2a015c2930df618f40f8857b05f209d4138899d003a00ac33892a10a0e0f1a2aac9bb140d143634585548a1715dc2ab85cc879f0f3c10845078dee1bc439188c71a4d138e8868149205510f694c971882df0944157855c826308cc0b7860a8027004c098443b8026584220bc01314cd0e9e009945e86d7004c3b5435380261e32187c01310dd0906009886c83471bdc37880f4832f090439741058e2a1ba2079c5770b1600ba009c0f3115e22b40cb80f3087622b418781050026068c1a9955f114610a42ff86af117a0dac1c2893b10e103ce1a988ad0ada068c0828013115e010c1879331074e1fdc4548831087a1c4c0798416887b22b4457835300864cc43fb87bf020a004c1878e1905b2536439f443b83460c3c0828c250025105eaaf88a2834722b445d8353020a004c187843b085e17fc451863b299e21c41b588bd052e26d2082c353020a111c45d410586a6041422085fe820b22b420b88bd06d621c418781a311460d4c31d833d0a16141c6928461020a549432983c519c6148c29286ba86d722bc1a9804306d624fa20bc30f0346228c1a98577088217fc35786fb29d9068e21b8352832f22a4458850d2aea4ae443f881b0f6a1e04388819703461c142b795b112f2509c96d418f89d205a40ee818e86a70d4c462830f178e230c0a4801286a70c3c6d088c481e718d40798416861f22bc45088ad061e22ec45883530892004a1a9c43d0bfe1114462885711460d4c085887086a7215c45186e7088a231428694eb09c622f41a988c2861f22844568857114625242ff88b110aa2314225801301fa) (q (ReplayFast.packedGroup 6 0x350c30f93190ab209344548d27078213aa08fc80310fa2714acd89ca805b3d14b6e96df1b4e1824306858901c603844aa824d115255ec33083670376369c30686092af6198424187190bfe360401693ad023e59c43fb48a9914222623fbc4cd2af6008432581010cc2120c6c09583005a0bdc3fb81d1058a2cc41ee8b388fef2dac3fb8aa09147255425096b5078a0f2c6888898914309347a28891114255bc2c48da7048e4f5c2a8861f2d6922865a68954912312944aa488fab120882438c04b1f1921be35c801490b33eac2258fdc86875bc40ef8005048e0934a738343068a511c2a385490a96006400e821110b221bc40a8345003a0d0c2a594470c1e539c0ef80050d2e24a49ad8cf490df0a64aed82f31282523c250874f11f121b611489432d3121661288feb10af34a4b658d2090ab1abc60488fc90a703eca424849847e1a8241fc6cd2a951dae4f38d392d5a4312044c08905121daa41ec657195120e636180a490630b3400a482da79e568499c481b913a4f9411c470787f621240cf89008c27067c424447f8c261c1c23f47f789ca091c1268b63162e056c36181c7062e1fdc00a858716c20294309813300e2213c62080b506a51fde0e3825116ce1cd408a865110790f5e1eb88148d7b307c35e47b78d3e00522a6c891160907660ec81d714b5121649b8092801b09fc006447f88fe153218cc48506311ed61fd89fe8f471cec58743af99c20eba3cac1d7189d029623f80a48f271d1c539478f845623fa133c8151132099c152478d8aba087c22588b484e709cc15182528ed709fc14590a88b5342c4112910a8abb16a413ec2250ab9087e13e8225043e429a13ed0b9042e431a044c21b04fa0222397c80321be5ba4112844b241d017e02f93548c9326045b645a9984e461a0e5ca2917260c645cd401583961e34324811904062e1400a8ba7123e072e5b486490b52072a324cb85002a1cfc5d342b7a22e186c88a40158c9200545d78aad056e2d64397876b17561e3c1268a268f1f1f243c6c2fd14811dae127872f802a19240e542b78c92005417781ca802b0be43248aad09ba1cbc5d5876b144e4ccc43387f3002a4ef45b440158c922ab40e684dd16b21cbc5d5876b144e4ccc430888d0f0e216c98988670a2e35140ac82b7120e091459180bb0cb208ec53489010802004c2b180148ed72d643248aad049a44445b4472f8c922ab41278b6922220be45ac464986061cbc1858baf0c922da2397c30b175e145c3b58d4517562e14127872f16d11dae1288bab07ea2de2397c76b286e1cba3b5d3dd174d1cbe55681150e5e05640ad8b5917421d7c10182f314811d7e272875e8e5f2ab43978ba109ca225c5b482f5175e1d7e09183ca8e5f1cbc5d7873f824659aa397caad0e66093c5b441cb975e2da455693cf0fe21e845d78b69155a072c08a84e104064e1c3978a408e67056c17a472f85e62d622d4c3070b5111f6512808116ed044608897371655117639b949685eb239c9e7421988b2023a0bfd56f08f901b60368105a9ce511c39781df2af605fcb78800508f60d0c30783450a96006400e8219020a1d1c3a8874d08ba0bd44cd8d8288bb1ccc18d42f5860e140c39489f51525041638a957b08f65cec391935b0e7e48dc0828feb165a5774549421988f632944f087470ea232ac8d78c5c82ff1cbc0ef96f1000a11ec19e84990e9e511ca73860f068a1ad4abd8715003a19dc345817f099a12d46158ca108ba20fc41c844f022a046418082f517d505fe3978499068a00741a1854b26b6539c0ef874f0d6a1a2c38a957b0c1e511cb7880050d2e5c746b5817f0f6e1cfcaed8bff1aae23dc2708219010a0204681473f84f209ccaf0417fabb609cc0bf8bea8e5f539c39747339b4e28ca397c1df0d7102ae05590f08e2715cc2b792688d7b40146d6900c8a9f319c1fb8c9288c731cc1fc8a4e875b1d3c49a411d8e3e27bc154829102390d1e5f08be90f462ada176c9cd0f2a43b422192248417500c955957483b7076c024804120f9076e506914c82cb1d3c4e140f181260c2c0784035808e00d404880c702ca024c0ed863082cb0244023944d02da0a5cabd8da6808f00d494080470e262f1c0b28345077e5314abd820b0eda3a1c1ef420ba502011c38984630e5e0594a628bc72af6346438a80350f9e152c68a84650932148c292872304160bb414c80df08b2038435e42ed978e1c54abd87231879082e048928082cb011c389928108c61cbc5e38035068e5314a2385470a92152c2a7957b0e2a2fb43998d15078e34640b283a908ca12643a793ad0a6233749ad95ce82cb0d1c2a78549288e05943a793ad1d0e4b3c66e890f07790596176846502ca00941054165875a059466e47338e66011402090588e6741ac01f90b688c711ec02387132502118c0238713298a4a02397d643008a33aa395cda71a611c4e6849063007e42aa27bc58309ed1c469e896b10c51190e0ea83dc8c772e041678c708c171a2c46f4581994606746504539803a09721eec73907ba2c0a28ad5892d920f92264c56f105911966988a608863160c699400d8f9a4a7414e821f133200346dd402b852618f40158672861f160c2c08e4710460c3a1aec59308c253341ae802526b6152c321955d10a617c21edc5932af10f661ed890b2b290f5e0508d80879b) (ReplayFast.packedGroup 6 0x9ec11190d884f742c40a48fd0845f00ec11794c51c562292117c03b2d3208a42bc953f27a100ee8de92110076400413d822f229a41f4a6c87bf0f564e4c13c8870807741f48a6803b045e15bca6c87bf0f56088c0fb427ba29a438c022822f0ade0a1c96887ab0f7e536483e422fa0fa0b642ec914d00820264141921301e6483c11295b10f561ecc3d887af0f7e1dfc3ee8883045e08cc15482971c32478c13d82db06420a6c34b86c70cdd0b6e14b80990082532c67442a9a29a0a0c90980f3241e0894ad887b30efe0104a6d811521c50a6e907914d044a0b5c218829b053a53fc8ca42838506478c2bb90e3229a01042b7828925a21ebc44188a712464832141d14d050615dc020856f25a21ebc44188a70b121ecc3bf82db055205e40e4850e855301042b7828325a21ebc44187b30efe1eac995862f0bb21e643cf9313111a0aa42f585fb254a52dc006889c855315bc96887b110e60f4c32e869d055116268a680410ade30022bbc115229a3ea402096fa8ab302643e294028aa718bc00688948a47286c0408b5a88634804907805f086114566728821266514362828ccf09030fd46774475845642ac221915688db5c5c2368cfe87fb1b543e7428589b6196caf3803084d71ae434f883f148107f6142822b102507ce042811e837b024c13540f3837a03cc60481f301e635620f9c6270c4a162c07985770cda06f6079830903e503ce0d385770d561a94240861504a218942e282af1b3e03cc0de85d50a1a07f413c804708ea23220fec48103fa1aac312858b0382096a0fec6a50902367c12882af0aee1aac31285c5037a092407981fd07fa0a4c2fe450d9b4238641fe450b9bce536c86644c7822a046455e4481890215dc18282fd0e021732260c5dd0789120624082550aee25cc2e685931b4e069c41386a5034605b426085a10e020c1c4c8886d2c62047c4f289a32a8e18d2260c57712862bf414985771286173457e86ab0a162654369870089733f5481e8ff91f45126e7d58f951f6e131c7e144818d56069c2bb8d9f12e6250c2858365048e1bc41218d67035619cc14b96ed14c20dc21fec0270492354a1e9c56f18b507962fc930b2795069e357857703ca1abc31286270cc60c240d342a98bf61cec31041e591fa58342c881a310a904f694695970e4501be03783050612331207cc68b111501be0108c3f1b3e00842e88747061603e4880928d2b120ff403795970d121ba418286a1041a091c184814103ca1e1207cc13d004a008419a83090ba21aa41b282f901f209d46a98247291208cc01084bb0dc228dcad395a321b2088c3f1413d80420cd418485d10d5212ec9e8823329120c1407c8247146e0f4c86c83cb04462cb207cc363051212ea010c30901f216540108625049e1d2412493d72b12126c9bf8579066a222c9e8813d004a0be431182a926e61204495449b81f209244458251055e1432010c251055e00849d8860103811206278849a827f4f4444780231a8503e612882af0c4a120409f80f90b8e17144758d9f110e26ac01385e1077e041207cc24f01f104fe3a48577027e070612882af11d60702010c0212761126e24d86a08903154c2ac854b0cf65572196c44b065911f6b92895088b70b2408f435b83ae0fdc335835b13a1106637f87090c410f4e424825527a25ac436441ed83ce07b48a143cd8456211a1dcd0b120a6442cb3f90ce876f128465e922884d717b4135821a873b019441242bd8c92094469442a78dc20f3212cc2bd179d092e1f9928e841b126440b420396de28741f98b76835f4dfc445874d01ee05bc391417f841a019c28a4163ab2a058c155849d094206a417341638d1612820a3d269212245c44bb924882872ce45938b25165e058c598411f828e2cd408f82c516cd047e0a1811f06062aaa0a1c143028e2cd45d282c516ce05fc1778b5682ff196c3628480828f050c17e830705e62d9c55588f116ad050e5d6830902862d9c1628b3482870c145d6411f85de2d5c17e8b35060a2eb408f8a250392044c0a1814708f6126423e8b9909c206bc99d4147860a0bf40a18b3502260bbc5ab8bad03c6047c51281c9139e133412c94751692095c34587a7048a0a9c2ca961482872cd408981730405047e08f824d16cd047e1908143174a047c2824143828e050c5554147891207441858bad2cea57420a1c2c522222cd41798b56823f07843a7853117062b04a1d84e515562eb43998b9e814756c471d9264811b17e43a083d280bf3d14048802d81a23d140168143112209442328147078a0f2c02f80e312aa047c04688a52dbe55bc0bf85891a860f04397405f92aa3d1405184c109724c6408f83c100be1cba0a3c1471e8a0944016814308ca2244068895504960ee4b1685df023e0f0439783679f962292125c80304a200b40a1846501a2092c11282c90b69092e128802d02861194068811e828f55bc7a241439e8a00b4ab7814704961d3c0a183c51a5a350c693839d06cd050e0a3824b0e9e4eb47a280e518f201a4ab796df005a038c07081430dea0b3c126841918da0fac08a85a884973d1445188a106ce092ca5c4147828e093445141479e8a00b412885231a4201c4034874f275a017cb748247028e2df45bf845b1635050e37c83b70d16050a291cf45079613944aa8523005a0f14b6f956f00be))))) (q (q (q (ReplayFast.packedGroup 6 0x47dc8247049a00ec0689029187e03cc0da85792aaa5b3c7f2902d201e15fc6d3805d13ca3f4401f857304120644acd95990f964ebc5af403382c605b4080803b045e00040688033211e45bc932910d1a0615a40bb819124c20efc923403382c605b4080803b045e03440b283bf006642348b68983248900ce0b18101007605941df80011a2a01340688563006641948b083311986175c207877f049a038c715956f0652023c1f7919f030a018422c83d701be1e92019c56302c6040401d8165077e000468a804d045e54843d788830066414c84292db049a038c715956f0652023c8cf818500c2116414383d711c6037e0c080a10c564ff406f4033820208bc000803b1a2a54843d9877f02c605941df803282cb05b4080822f000203440b281bf211645acb3f91d2837f0404000803b009a06fc858844927fa45c20dfc101000208bc0b680d107720404000822f02da0594117800100763454a9087b30efe03440948449178e42420b2c0d1211a45b492f89852215058e080803b049a0414b5a4101837e05b419e80d102020934452887d1f9616ec2d4805f0ed21ffc3c0894526ea26b2080c1bf02da0cf4b6e810103b6058c12f8065011e012c1e6857d078a0f2c1548633093a12841d58164855316ec126959508d2360442682f311a5097e19e805f1a3e59f48b691590d3a13da0c2cc170c1633ba080c1bf067a058c212816d01c6038419e80d107960f141dc8101030a10dc84392512cfe473a0c2c43722cd058e128811f037e55bc126824702da0cf40688b1b16da2d740e8802d0b7630bc12f853307025b54414818505725b643b98163167d06fe15480f320523e7c7e880d120563fd42ba81bf2b3616dc67842a99fa215d402480d1205a3e7c81582a91fea196ca1242a9a0563e7c7e880d10e3602647fa41ff81a245ac0ff922a853b489c21a9230814707dc05189b085374194678913a852f0cf498d856d0ace03cc9324185849a2a4c117833d048e2bdc0be8d9f005a5624452417d82fa09340c282bd152506160c28e03060205f41268c2904a2021414b82cf2d090a5e068822f1f3e0cf4021815f20563f447fa89af037e0264a1286c502b2219438d4185849a05f412880d119b62a4c0428f9f20563f447fa809905921c6a0becc4102fa093414b96cb018a0784b3790bb04a21dec02f83b708de0d143a7801d08f105f612682510ba2343c4138763068606120abc17902fa055c972425f95ee061612f829b053a367cb3785a11852094431d8b112d6a124c0c280a12cee28fc1638c72853b367c14e429b84be367c14d829d83c203146cf90bb16225ad4035802885370944b4282cf05790a1649983f51869097e1428c2900be094414d829d186e1d9412f8d692cee031c3de8c7318ea17cc205429d850a0a6c02f80d1053a06243fc8d1d0eda144449982eb092609e44b3429d850a0a6c02f847b1526242c452429b80be0944b4e96850636031c3de86090b2e0a6cabd8661058a2fea14dc25105a651fa142c28507c60a5e2c396b4850b078402f828d050a017c6b48c36851b0784b7696b4850b161c004863321750a0e244828484ff360439396150b32120a13dc115060109ae449861c846f2c846178b6483db15e42e886b10519061e21381818b6616dc00a415f949203cc3f041278d661a2c07994a2821702041ad40598bae160c19785630f52016419792b90eb60b740af83a4800300ec11780011b42049ca75810a824f54042a3804f032a0604b3d881901261fec0934181809e061c1838630824f170c10940f18af2173a003c18110310006117803b29d6000423d800701e246a48d6869b10dd03c607881270d36001c23d94eb10dd049e003847b29d61a7c003917101e207b4093902c83db001c078917121220ad41ba83292461042e35c87b681e353ac932800724ce45b42b9810923aa42342ec80412b621eac3d987af0f7e1dfc44194d92806229c11b92d90a1e0afca6d92a5039252449c3401f8ac645ba003c2970faa15ec027847b01262344078801f024a4d941588094800300ec117800129d654046d0856124ce45c4934810923b242442ec959b008256c46db84550f561ecc30c87bf0efe5364a6d86c503920564af540018076000414888528003192c01d822f29d600043ea883f000e07b48f9918f228641e48f785650d3a161402083330c5a20d422881f90f561ea42f191f4800f192ca75826b0faa09fc141869d04f6290457e800720e201040854283a2da46a48469251053a34fa13dc27f0d3a290457e912d000f09fc29340018c9600ec11794eb021209e40f6800122da44b48a18add0d3a15940068585053a154c3ec88752de214a416b85bd22de07442f186e7064645ac3f683bf1076458422783312ac61692000c27929d609ec000804120e241e4846829d000e1ee46dd427b8ae607b4a75827b23e6463c83c85852de247d428486e723e20efc0c191ea84f709e42b981f90f5653ac13d827929d6042eb78857303f21eac3e6929d050646a414e85a515024944085922c850718bc2b981f90f661dfc3d5869d001a20d473a907123561b9c37286e30992469c30b83bf2346238c29f830f12f109ee92c800d234902ce059883e845f00ec11794eb06ce08a2117c03b045e01347bd803b045e5314452422f845e08cc11480f31336) (ReplayFast.packedGroup 6 0x174c0a5803b1fa20e348b48005000242c40248037005e007c30a83bf12b2106c89d411d829608bc124802f003e185408e814d10f1052e2af8fd1005e18541c2854322750476aa2845322b25624896402fa2de0094117803b0ad2094430a8001221a0114017902b178e2dc49348693235500be012800102924432012c33d0abe0924012802f01e6052c4f68362805f0cf42af8249005d009619e855f04920094017c229004e562402f967c804b0cf4017833d0abe092401393d1004a0474325833d004e4dd413c86cd0c4a189c139411d84920cf42af80272b12192c30a95a72aba594408e8223002a194431c415f8c2a443496c90ce829b220c96c913a803f15a400f414b8c2a49a4816854323b104760ed803b0c2a40ac7e8902d0c6e112c2eb8435088a3ee480d90231b46409a017c2491b3e00bc4458026805f1a2c2e38d9f01e6009c0a593d1004a070c6cf802701e6171c0a582a12b121d342e281db00760944157861501ee06bc0b7802f0baa04742718061067d052e013881f11161d344c6406180c200ea09bc009012101260068183067a41940ed857505aa0b340fc87b30ffa541c0c1800d067a123c844869700923e7caeb814906da069caae90532106533c33e4049830600348328575067a076c16a82cd03f21ecc3fe848f2112367caec805f289a0122006c14d211200340c681a7211a41941128183026e023c00e804b20a60a1c21b8f4f210e3494841413783060cf40ed9065211a0094031806500be052c13c82872896414a024c1a7211a060c829815f088e10dc356908b210e53a42308653026d00360c68d9f211a05348449065030642440248289069e08947a787ab210606fc261846120e200342109078831b05348448183067a3e7c83281490446414c0c6908d2bae07fc4688923107e54720ffc1830aea422c222909103fe10bc84341ff846a50a484184570d190636832818d211106fe33c8182831b069c84882890446060c19e84450cfa422c0c6908306da54720a6c14f1f3e053482981bf2122060c19e81db20ca012c0798fcb211a41c41c096ad085209e4a5e9086837f10fc0c1c183211200040a6905283070004829818320fa2f1c0df4183a0ca42440ff8183211907fe83e94eb20a653140dfc1491f3d060e117800120a6263c3d5907d0ae610e484381e70892422c0079085211e0cc42eb81830986118483884210b0a504c83c41838002414c83e84492116423c1178d3b0ae610e4843800f210a079c84185830305039e36280e682ff05fc5a841b58c22163a0c8c2210ba105fe5bd8b0115450596b5480d713a902ae793800101563ee20b1c0f508ce0e720afd50707020df48449053094210dc23090868297467c204412f92d61a1a096c29901122caa080c93717d5037ea44817e816304b409787668147028c05690f3088648e2056c42d0856086a051d0f5247a10e49194087889610d4882405d80ba40347d9844320090186196836280bb08ac486403f88ea10cc8a8403d8f1a00fc6cf803d00ba085c7f0844b1f59017642c8fcc807b00fc01e8ae0807f088c10e946e807b2164019c2171fdd002e0268218801300fc01e800b0066091c126805d007600240438061070602541348c1680c303cc12885d11516002401d811f099a0d942d0925d00c21db421a924d1b46211a043c03300e20934123800b007a00fc02e80090076094408f84cd0ba21684b37847b00c24c8470181c5010e369c3b685f10b760e6435f84b70142028c58b8aa1158a2d92051c743014617ec54e8b2112062c7a051c0ad0c69021e128803f023e002c2d08247049a17ccb43823680c327940568b7516422e345b2836d053e2362004c03b04a2174403880f32cde42ec0f096cb2dda161c03580091b3a17c432980a1182e0db414e405d806601c4128800b06ca1744079824d2cde0cf461f800101424e4400e84ea807f08bc19e803300e203440af96990b7600fc111829a807f08bc19e8071190d00f6019824d007a08bc19e83cb010a2bda01ec033001603cc01e833d0002017401f8149216101760a4821a807f00cc2b9814901a200f419e800120a6566c867403d806600ec128800b06ca03cc01e916b088a45c201ec03b00e215d4b3e8403170e00f40ff835d161100f601d842f088a081492a94cf06c5002e005803b0066034401f838500ba59f401d803d20c90176005803b006600fc1c2887d01a2089c14d403f801621f401d803300e2034402e96930b763d1401f405d801645b4846887d01a2566c8ea400b8066034402e800b067a00048b6908d00e200e411780a30f661dfc2079245001e0efc30792508017017401980d1001645bc71d87b30efe01841df908f12f2491a030c033001645bc2b480d1016248bc002925b02960cf4000803301a242c405890f10b7600148619107071a22ca005c56300ba00cc038833d000200e411780d100c242c48298e3b0162064427f87b321e243f40058775077e021c002838d220d01860a4803280bb0cf4000803300ba0524885405d867a00cc038824d00ba11ec0008c39045e034403080df15410186117800118720944068967700c22aec58680df822a0ee2030c1e10a621d3c169801480bb00040388370807f423467891d48067040411780d100663e7c01f8fd12cfe3fd201fc101045e0944019811f1f3e)) (q (ReplayFast.packedGroup 6 0x164167817e80b331945648c6b08be311a025c00904a203444288da7059e5602015c00b00560934b65800904a233bc28283eb006b35ec5c8402b806a0784005874f048e3104b3790bb00ce065434c806b042a151c2a8802b14fd010629a8b3c806b010412680c1018a091c2c38251023e002400596cb188200d44f280b527e234b449b8b4300960fac5a08b5f17122e4c553805917150316020847701830934070868b2d6a094408f80e10d16005439d8717275a133433b824d00164fc412396cb2cde26944f280150ca2099c21d81208083002c7f5825101c60d94079966f00824e44a75801d01420934aed83d68083002c7f580c701c659bc050800b18820304b6580c50082093497b40e380163fac12885d081c3002cb3782aa818f002c0f096ed29361c5c126966f2d4900ce7f580f3018e00cc7ee40c78446460a034c069125102460058090817f03e46a940af8e9a43fc9a48249093d023e5bd832111b5021ea73802680cb019422d8bf280d303cc034406585fa319c0328ae306120bcc66888f118a10196181830718ce0b145f940598d0636aa02ad3530325012e5ad8aa316f602fc5b9404584a2047c004800b182e0fac1fa8d052d9618d201ac0090016094442b402d80b21de2014c25100521744005966f014216ec195817c805300b4258801b801616ec014400b84a205b402a800b006a01140168065011e012c057801b010d02be3a78c3a810f4e84b5a4045806a4e8402a816d19de0eb460b403580165b7c9d0824701c20154004816d1a62342c02286972af61caca268035010e2bdc60b89450cea2204236876a810f002c004805502da0114abd872b27421ae438a81630e8e34c4070808707ea18ec66b8675129e0f2a043c00b001201540b680452af61caca2682471a62342c128878d023d01169d080d480174e840718055001205b4194800b03620114698872b2af606d444c4045a88e021c1df80e300160ca4026808f2ade0ecc1738531008a1c5c6d3804d0f9e12842a493ef097a0ef2043d44701c6002c026808f1c565b7cab793a100aa00244dc83c71a6213cc2728c7902e20b8c3b880638532360202acbc702da4e8402a806300be2bda031c055010e03940b685bb289a09ec10f4055a742015405785bb171e015403180af2daa2f1c1e5956f0d4e1ab41e0834d0bba162c25b8d430dbe0bdc9a98499298e0bcc38040af80aa2f1c9d096df015e018cb6e956f048e03840b6805f19de305c66286a70d5a523c07b86690bba1274367861e810f5b74ab793a101c6038402a8bc7001205b412896b5057a348435386ad05ce126413b83e307820e742ee860d00be19846624055978e002402a8d31104e09340b68cef113235a40164055978e091c9d08d0b010e0a34004816d04a234a402a969a815f23bc0314087adba091c9d080c7178e05b404380af04d216c444c87f90eda0eac3308d80815f00641238d0b2742031c5e383e1075202bca6380e903f6209c60440e981aa05b40748571236103a6a63859b02da20440048251023e02540748b7516b629bc61140e987ea18d466b829315f9035600482510a1902be9d0816d00be369c3fc8cee810f55bc1238d0b274205b4047806500be0612031cbc70789015645a837b23610116071804d011e5b7c39387190a624b141a284a109ca0ff49f740418d5209441e28d43076900e650383fb15c500be0ea826a804b20546c093490e45006e09b80250122018c047801b01c25abc12385bb07ca084439585510c3d0096048824d171e04dc2e8824d004a14341d984e50c8e0da2012c299004a022445a8cf32446454c875919b23ca01140758dc8804b0a6409b8089004a017c43d803d023e2c941fc8a15049a5302012c12d043e112c2ae401f810e20ca000c01f0c2a00bc024855f01e600948b7916b1fa245c494f83a1110a1dfc222800102ee536c89d4025803e03cc024802500821c4c11795270f661dfc01c800102ee536c22491d880730124012822f003e03cc38995270f5e220c017861524c24b648e94001803e00eca628001007208bc0178615221242c4886839f043500be02a802f003e185402480f3004a0104389803b045e00040fb910d0f5e220c96d820721f901de5b2897d16c501562af802f2162000419e801f01e63f448b786152276150c3128627097612cc6a0402f8abe133400f804901e649fc01780771e7e40ac8b7926903ce00943898fa9007608bc3d587b3077e1efc95c877f248e25e4198897501360354069817500aa0d4c8eb884f268a39ac21c95fe80ef00bc00f80f30092133430a8077007608bc1df8147015e11542eb85d9238902be2b5927f009218547208fd122c20cc42eb8cc325b6172404d80d501a621fc0ba87bf25720e9489d81eb269e1b2c02a8353109e10e4256405580aa03a43ad4077803e03cc012844b22e100be00f80f300ee45c4225802e80ef007c012802fa9ce00ea00fc01f0c2a49948b691d50bb2157c0129029045e2b7a00fc077004a000403b8049004a08bc00f95270f5a1d843d788830f661dfc01d855f005e185422a815f25b202bc29d8ff50b7e24e41c691c123a200141df91d3010204a2057d2db1af2471203bc02f029a458402483310abe3f4408e814b000242c401b801f0c2a44ec96d8cc30b9207ac43f8077015d05362d0855f023a) (q (ReplayFast.packedGroup 6 0x2f940108be90e6a2184421884b292e2f8c5ed874f1cee2b045f08347156e101423f882f17bd0316062817517b200041f68bdb17ba205430297570e7e50dc2e280cb061a0eac10240c5818a2f6207fd4351651031607f80008073031c56883f71591008618580250102008401c83090d72367c04994e700b900e61848021018a1cb40128747151a2a2c39186d68043008401c413182660a72010c73f06120084098830b01260204180811501223ee2098c3f904d60b145fe4021861200840128270818b145c24983f7007202040489024807303140cc8038818b05ac13c8cd680730c2cb18847b0dc20be40bc80391592031c56383f7018a2b4cb8c8aa110c222343c3885f1016020c2db96e501b20e5c20c856d0086201c17040c582f20c2c01c8ac9018e0fdcb18847b004a00841248ab301762a8404180dd0f0e218428d84cd0f2500e60bc830b08f60094b3b8c23099a38fc09880c5007105e6185816b058a2b420b5c309061611ec0128747060a07040b58abd02f605e426686fd0da2135c605417b846a06fc0f84179861205ac23d8305004a1d1c0bc8c0b11e62a1a0bcc30902d62ccc17c8bd5060a2f8c0b8830b157a11ec0e080250d9605ec9ed81790de6082c7408c0d00421e4a105cbe302e2300c1548d9711aa16dc3a1802f0e16082ca1842a98e8e06fe01092cc82f705c4041884b109e1e1c3f987f527822ed41248c0c82f30c2417c816b17aa4f6c1cc830517c605c423d81c10e8e05e46018e81000230320bcc82b053d05ae23d8309060a0704185963105f20094370816b02f65c742668c2301fe2f4c28d815910ba4c340df817882f758c435f86d10552134c0ad8da91846257c0ba895d01fe2f4c041851b02f60b8442d885d10c2029c05487df108a4c343c382df095e05e406e928f01d6176c1d180b928a905ae2e5816b01a90aa6022816b17c1070618580250e8e2a6455c8bf1099a134c37e86d117dd06fe26396771d81068e03f80e0826309a4364402581e60c1437881c10cbe19940988025024b1bec2d54025824a009415481c1012211941b841258382197c33286a7024a068a012c1bf0e7a06fc3338747004909ce139802a855f50cc08f42a98cce55aa0e0c65f0cca05bc0e086c885070464141429f8002061214ec1cf0bdd01360268afa850309e4140429b83860eba149c3ff2ab90a4618e805484574dc42308060818b08ac1fa80c481b70fec21e80da851b0c9c129428b87f20fd40334273880e01ba133c17507f22f9210bd5df07f207e210aca4105a605d2109c23f04e501866cf806084230fec4f99718818b0fdc062420f94e203e206fd28d01bd07be609896112c62afc3408bd6827f040c46e828b215504c61e081258262061201dc09303f20a9a00fc01f0075041e2a780e881fb2dec03f80f6800f001c2e386b10d52367ca7580270b2a03f41e285dd036a041c2f88249027d041e65a860703de0a84b009523042103f607e80071246171c3548d9f29d6009c2ca81ef04d2083c10a40fda9d6001c2e386b11b3e009c2ca81a70796085c5a380fd020e07bc13340079b3e53ac01385952e66128425280070ea604940499523274e50dc10983bb07b1001e2ca829125a65cbc8a089eb000d0a2615b9104801300242f34039801200e2143c0090aa90a1600495aa825f002409742778012148a088c009022109ae00484628407002410141d980120762014c0290a99072e00481ca802300a400841678012059a134c0290ce1099e014834883e300240f842658012128a130c00909a1097e0048264819f0024067425580120fa2128c0290b3d093600489c6848f00246564237801232ea11ac009070d08ae0048350844f0024519422380520c5210fc009067503fe00480fe843b00244a6421980121df210bc00906f108560148500841300242384207801234aa102c02911d107fe0148c5683f700244fe41f9801226da0fbc0290671079e014866083c3002416041db805209820e1c029072506fe01488c6836b00a444341b18012597a0d7c0092ca5064e0049146831b00245414185801209520c1c009119905fe00488ca82fb002451741778012290a0bac009146105c60048a3c82db002450941638012287a0afc009142905360048a008297002450d41478012291a09bc009143104a60048a2a82430024510411d80122942082c009152d03e60048a4c81ef002453640e980122962072c00914f1038e0048a2281c3002451a40d58012280a068c0091451031e0048a04818b002450740c180122a6a037c00914a5019e0048a5680b3002452d40558012293a025c00914b901160048a3a8057002452a402980120aba00dc4b50ca611ba005c00b043a088c853400b9a6a3eaa004c0090016091cb37824d00b200ac12880d50052028400d8c3f009655ec56d93fc8013002cb37824d00b200ac06a80290142006c02f8595001100a60608044801300a41e28399049a002c02c802b01aa59bc004825101e6015408f80452d760fd4050806707522d945548b9d00de20b45d440558052002c128824d00b203cc01580d5048e59bc07280c10d16028400d806f27a20cd401186b100a90306004863507ea1dba014c4b1049a0164128800900565a14082802905720a12033c00b1c050166005966f005633bc60b8cc5034a267c12b83070612) (ReplayFast.packedGroup 6 0x944354800704d203cc00c849d01860f6c01f81a507b20eac4e4403f847a018a00cc06d0ea61cfca1b80190c0a4b34079803f0b8a032c1d581db036a081407a8513049e2a340038299061900fe12780910ea60064966973301e60004104803f00b6001c250804d02c9016e01f80910ea601b400c92cd01e650dcbad92c5014606ac0d692e7077e023ca64403f841202443a9806d00324b34aae80f31cee1814000861526e2191c12e805b003a4e44176805d250207f401f80d712261e3c83a405b8ea601b400c92cd1cee181412e801d272202441ae8191004d0136302838b00b6013406140a389f2016c093408f90320da2026c2cb044500d629c93908047023c63540198046093c00c800104120fb401a402382720066036875301460064011804d183218a430080ed0c3d013605180230032013403687530d524e441e285dd0c3d028e026849900da03c405181a7000e1aa414c8421008e09e4a1b824f0362171c2e28091019e000439f875304a2151435f81c3139209242ea85dd0e220f1c266800b04c205040e580ee828318549fd87390c6e0c8c3f887eb0f42222437588b70bd622143bf81410872126c82581570a15002e30a80331fb615ac2f58637110a1dfc0a08439001505068b190671c4a3f4a078c04d0146093c03694370e7e094418640a3814607a41278cc481473064026835f00be028c076d3fd1981028e036805f0ea618a460c834102de33043a986290c02180c6ba81e70c7a093c13f404d8122033c3a980f102d600640a080f100da00040b58019009a0dcc00e975b09ca024407690d312b6107ca7580f3014505ae0788091019e00040b580ed07624e4454a416b83124ff482e404d81e202440678753009a0506b3c8361245101360368091019e3e8c078975b09ca1d4c076862501e6256c398804d272103c6036975b09ca4c8c00094370e7e03bc6b880ed00da5d6c2729323286e1cfc16780f918d631845648c6300fe20e2077c0f104c1033e0368001286e1cfc23d93232eb61394067826101de03c65518b7b0e662dca077c47b019e03c43a980ee81e335dc24b8014819f11ec06780f1264633ba093c473004d03c6067847b2646049c60b40cf88f61d4c06780ef81de1fe431440ef80da00041b7838908f65d6c27280910ea603b41d8832b06ee189407993910e623ebc80840ed80da1d4c96281a92eb613943e9882f21a65c4400c80232722187a067c06d0ea611ec96281a9012232f406797330d2203c419589c10c3d033e036975b09ca02443a98d750c520ab465a8fea810f068c596406d812201b404380ef00da0884067406d80da033c9668091004e03bc3a6875500be33ba072c0850295033e000824f00aa0b3c57b8b7d07da058a05cc0b901b902be3a68249015e0326445868b01e61ada050cccf07ee0822035c29b0845014604880a101da050412287510d160004072815502d60d9407982ef05fa0c944c680cf0e4a0144abb80c900d6237a0b5c0a101da0c0c182800105de0bf4114825e8283050405084a482830284076815501220dc2072c0a101da0c1407240ed849e089a072c0e51b86007400085d12d9e30fc3458afd05fa0a32072c1df0606000419e822f023e02844fb818701c9028617e80ed2b2a093c0f18757028206cc0dc80a1054a0aac2e8871f0c821aec1778275003a5b7c7f58b6d068a017a0a0c1e301da34f412782ef02822bf4ac1872506ca0eb20a0c0910ba23fac00a82cd165903b612781e30eae050488082fd02d60a840ba80ed036655dc1718ef905d2152c31e823f079e0eb400c880100be1672076c1e3049e0bf40b582a102ea0a8c0a091010eae03b40cb81950e42151c1298305003a200402f852d0b3905d61b285952aee0654076416b849e09140b580bf0ba105ae17e8141220205ac02f8beb05922db20b5c24505fa1d5c0aa81df011226342f4414183c61d5c17e92d302821a540b582e50c8a23d40db8cb882d74b4c0a0869501ea065cacb82e30401055618182fd01250396394850324bd033606681230cae0a54072412381c20fe45fe40cd907a2faa02ac05516ba073c0aa8c6f18ba0c64636812318ea00840b58c730fb65c4c5dc80cd0c2205d4880824282eb01540aa8c6f18ba0c6463681cf02d631cc5ae812318ea00843ed971329122ee20b5cc5d00aa01e40aa8c6f063231b404897570e0a021a0aad6b500d201e2091c2d516b902c601b807329a90276246826c80f35ad41488b5d00aa31c40eb8c5d07ee124c0108c770e6e11749f6886118da1e1c06e80bb1772000462e8c7108fa31ca009c5fb01760c5c0eb95c10422352432c80db10b6219c039807926264cd444e85d90132004c04e80ff1181004e009836b2a2202c43dd40ff817605640aa881a818b03145f28bd902d605d407f8ab7039205e45ec80ff156e05ac0628be502ea008452085b302465d245f1412382ea2f640108a4102d603145f2873b0b662f6c1f980bd024613c41e4839903c905e65f4873511ae2ca207fc0ff165203145f284f517d21cd40ba81cf02d6235c5ec40ff82ea03145f2816b07e602f45f187410ab621843c380fe82d703140b5826717b105ae5ee881517b203145f2816b0b6e2ca20b5c17517b203145f2802117d21cd40b5880d111a52b45d98175010252241a5848d072905ae0ba8bd9018a)))) (q (q (ReplayFast.packedGroup 6 0x4a200dc0ef0d2e5c0400083f917d6008c73b8bef0036031448f80930a0e0a9a00dc3f90002008c00d8ab909b2334c321400780360fe40008beb1572008c003873317dd006e1fc810105a62902003ce772e0100169918155000e037c0d38005112e078c3ab80690036194c210841d0e3a155c044829909ca065401e8b2c803700140488007034e34e4b54810305fa0442003c1e30eae01a444b800500020554122813905fa0bbc00384e50316017c59e868b13ee1c0402996150462560a003c05104f602440204005a646055444b8091099a078c3ab8069000211ec18182fd048a0bbc00284e5077e062c0b280070af604bc12d8ccb147e1a3c7f58143013e047c14083f903f5001e25f86b52af627dc7f5868507be050c09080b2800b0bbc12282fd00d2225c048805103be539c002801b04de001c096405383720654155401f82de141a007c5b9030d000639f80010b561bec00f8309000213d404985ab06b24c8c04886e100aa046400782c501c1003e169821b067a014c056800f045e4414858864703ea436a007c14f1f76191c0078fb10935014e7de910701ae415a00fc01f00020c2427a809306b202441b4805d0c8e07f4043401f824a0006000852503c6071427a83010612007c012820d2e3a0fc412686d3004231342c08bea803f0c2400081e31255000618484f501260c040e3874b0a620464273809100a6069c00f805729ce00045ca91050eee0182000c001027e0dfc377401f834e086ca73849900f25574066822b003d014e18484f501260c040e3874b0a620464273809100a6126403c8535000a059c0554079831a32a2029c30100a614d402bcbeb19463284162819d00aa0bc462640538c1e001429b96cd00ca048c6518ca1080e0a2201bc059132e264c03584a7033232541fd81d90e82023464e807915aa501c26f885b10ba1f7c9868889006e08cc02b8c4b0f921f9440486c5092a0b7c9c385d910ee500c2f286eb015203ac28a87c30f82193c2ac8c810fa221ac0298d67133215fc6c84057806e023464e805900d6066464a83fb00f22b54a038861111a217444480c30e820bcc50580c50cde57a4488811b054e03ec109841904fa005201bc08d193a01640358199192a0fec03c8ad5280e2184446885d261a216c98984df0e8207644cb8993177e17ec05d892f1cc608e45348037014e176402b82d905e6206c08780c480af01ac5df85fb011a327402c8199192a0fec03c8ad5280e216c98984df125e264c4cb8e63006e029c430888d0e8229a405d82390bb203fc2f2823b00ae50843ef8c4b045a105a03cc19900f205a40468c9d00b201ac0cc8c9509da136c0a98515073213142028283060e29020a9c199192a0164035808d193a136c999885f107613b40b48c8107524f5420283c92b72129419e909b24f245ec925853f089902360cc8c9500b201ac0d1815315aa4fd42778c810732563c0464153861201ac0cc8c950e8201641fd80c5034a054c08d8d9a834b068c0358199192a01644678c150732320426e8514834701e40cccc750ebe39dc6408059039e01ac64e87350bf202f463494270029048608f815707f20fac0904197a57e004208cc4f104f502ce059899a81fb08cc008402380460bf45fb82c916f503de07e802300ca03dc1fd81d709125704108885f033e1e440a8811502322b9c17f8bf68113069c0444191976e0042067cb29019e0aec54f418d85aa2db2082c3f907ea04120c3c181023d048e180811b17d500060008122819b00040664185800207ba0bdc00103e505e600082ae82eb0004107416f8002085a004c00100110196000806482d700041424165800207b20abc0010405047e000811e820f0004083414180021bda09cc00104c904be0008262824f000461f40f580020c7a078c001046d03be000823481db000410f40e9800233ca06fc00106c9033e0008206819700043a240c980021742061c0010eb103060008abe817f00045eb40af80022ef2051c00118fd023e00080e880db0004569406b80023262031c0011819016e0008c92809b000463940478002323201fc001178900d600080c0806700046094027800234da00ec001191100660008c9a802300040c2400b80021412003d5411fd50006127800719de00640508000800f093c0058d19000e002c0ff4007800e00640008219004e0952005c625001600fc00c80070022002c00082550032000410c801d004f0b0c0f8401d8032000410c8d9f015e3f6c01986db0e9a03cc35b82930b8e17140368309025e1b9c18384fb05360e641df818d105a0cdc143400b803a001c13486a90be207dc02680191b3e009c00082190b8e54042e281c30d52069c3a68047006a18fc4e482790baa1774005404d8b8e1d3402682492a7e1c42026c5c50b8e17c40e186a903ee09a402689c9049202fa026c6a90e9a1304036401d8e9a01b42c681b5003a013435484c0809b007401fcd9f004e1d3412480c8803b1d342c685c70b8a01b49c8801d00d500d614c808903e1004600397351b3e32dc01340078e9a01b49668d9f0b8e1714302801104d217c412881c3000e0f1401383ab0442037c4e483db0349001e3a692cd0b8a171c30280110be2070c01a800680231d3403692cd01e6171c49e8011075606b2003c74d00da4b349c8801d0b8a171c30285f10386) (ReplayFast.packedGroup 6 0x6c00e800d0e9e013402a822f0a560efc00892bf00120fac1fc811c809b0134048801b003a003402790092dda16dc7d981dd2c3d013e048804d003603cc02e404d8036024402680df0e9e14ac02a84e529d64dc407986bc809b024400d801d001a08bc02a8485009a402430d900a809b013c44f401b812200740068055009a01a407c81cf0002008c26a84e118c62b2473b8c5f0496278c3c18199103a126400d8ce480d3013402a800d00d2168407a849918c227d4037c001004613942798c6310722b22034c04d0002008c02a800d00d213942798c63045e2b24361800900de032424c80a518c101be80483bf032d0136006804d045d01a68039041024e3572026c055009a003400e83eb07f2047473b802b0d860b5402c89370932031c052806e80cb17e49524053822e014a026c00d003a000402583f9045d0076026801d012201a402384e5011e0034032808300020064246903909c201b440280c901ea40ea00ec069008e39dc0518065003a01cc24c80f480e7023c0488069008e39dc051806500e60034041801d09320324814401d811e0c6400e4073811e0fb402a8e77014501a6005806500020064361808f001a020c3a78069003a02940368ac10099018e99c8399032d018600882330971017e16a800c808b0c1c003400d8296047c5ad83f9001a1a5c07a80c904ee007e0489028801b2d7400a805f126e0032009c0b729a900365b2801f16d600c44308787023e052c48a891900c212240098b1709b601145a786c50e6a073c006928f16be2edc95f839900ed003608f814b123224540228b4f00be05cc244801f16d600c4031806110b601cc069800c80e701145a783130296073c0a2836a80c7066c0ae816101b602c4108405f8296047c02f814b008a2d3c00f8b6b1542056408a87030f3a1e7c3c8878716b6015e0e784110139007e00a814b023e00043a38b6506161d041fd8aa100aa007c41b8b62808b011417c8b6a808b2d6c17b8aa1091a047c39a805716ca00543a7814b023e2d6c1fc80450dba0bcc50580070226018c14e812b02660f5c5b0813d093204ea031c14b017a2d7c73b8b5c80af052c5ad810b05e6001c0898062808b052c08f8b6300ae2d943a0848900e62dac13b879527da101c5af804516c101ce08f814b00ae2d941fd8b630e82156c42e930d06120bec0038b3b1541015e02b806385ee2a82030c14b023e017e1fc8b5a80af2d8c0008b6b0d86047c39a814b039e056c48d82f3000d011608f804516b6052c1a5811f07f61d0413b80910926525c085885f0212202c1c7837108c210dc811404596b6052c1fd874112ae02eca448b1680832edc02a400f8d2e003a01dc105004e0fdc01a4033800e29f4418401b8732006a014c79b004b0bf4003401b831e13a401440078036001c18180c48037009400d8007018a001453e40258036000400380c5000a19bc0de40078082290402b801b126e009401d8033000e1d0cb7e87f10f1210040cd8045059e0bd454f4057859e2cb2028c0bd0bf21d0c0ea83110fe21fa43f787891046223412583d52e4601cc2c185e50bc621a42e086c110ea09043ae867f06a90116167801b00022ce2020c2cf0036000459c80330e86009400396fd0fda1fbc44d888d007616ccadd870d0d2e57a424586a280770b3c5954033859e047a012c01b004a00140204025803608543ab800102ee0384560803a803700cc0628051004a001c9db801a806701140198303048a2ac2029c10d29a90146019801b09b60144182805280a3014400d84db0066009406280570a7a035202bc01b004a0314185853d02ed011607e830501fa006c02284db0066014e1818ac280a3122400d404584660044019804506060352022c02500361d0400381d7266650141818a9e8067014400d84dd004a01144978033039a1d040039747280a17ec430888d1262216c989889d0b0a104c24484dd125e0734ba388610f0e1ed4054888d0e8229a442d9313266a176404c81eb0bf6217c41d811500ad0116029801b09ba073401280072e8e21749868173008a05f2029c01b09ba0bbc029405789ba218c227833301fd014e00d8025000e4edc062405180a2014c12280c500360734012800709ba5d1c43387f327c603149e7817680a70c1400d81cd004a001c26e974710ce1fcc9de80c480a304a4589807f004a006c26e8707025100f603a80b88067006c0e68025000e1374ba38861111a00cc0af82d10f4600f406240338036009400384dd00a6121c01980510b5a1954b8d40538b4617dcaa6403380360734012800709ba5d1c019885d111205cc07380cf05de2c9a028c01b004a001c0198909120a121c34b805101d25c6a028c4dd0c9a1a74376954d0bea4b7a019c69714f9009600d8025018a00cc18582f90182444405f40338066006c01293dd0189009600d82ef060a0c0c2448184803f0094479401b80360bbc5998a7d060a303c12c868b02e2018c1818abd00a6001c5ea86c502b2014405d801e80a30144a1a4053839e05c2028c3a70f05007e1228bb4800f001c077401b99aa0312003c01f003629040028007018901160fc938680830314167815e803f006c520816b01de00043a7800501c205dc56080c51cee035439980448037006c070801b01de00040bb8697003e247c0d7401f803e024c153403d848a)) (q (ReplayFast.packedGroup 6 0x76001801901a20534162800705ea056417981368037006400d801d0006335400e8ba900062aa417988f116a9007600181d1023e007c00e9303277d007e001811f13464f8a00ec03101a1006e00182c50089005e05d801680330c241828007058a000a00bc2450001003e17e80328003003c00040138fe21e243f6879103aa004c02b401580a20192009c149021a045c06e80d90172004a007c01105920092000c011001e2c8400280011631003e008816d023e0fec0eb874106062a7426e851f10ba4c3417e800701160bbc58a400ba79e1fc43f387a109c21b0c1ee8b0708720682000c03305fa08240198001019205ec0c082fd002208cc001827907f200bc8ea8049265645b2000c033001e0004048803304f20c84008800b041208cc1fc90d880030bf4000400f819200540078091002e006400a817b010a09140c9808101c6275c0b64019802a333c0018491014259da00bd6211b890056b108015002e004400c8181019202440428dc4803300ec013803f006a02ec04181d701ba1e1c43083050281005e122803b199e59dc001400d859e000a004c01505a6000e0018489002d000e001800d06120b240034003803a006400b80cb0002000cb18801b142e14744308787001a002400f8ad68013000c00d8001002e032cb188a170a3a21843c3800d00320074004801f159d002600e8019002e032c00080032c62006c50b851d10c222343c3885b108a2074006802100da23b4016839900562b34a1693ed2e4637b4723839b00f60022016c6c30e1e066ca1a402bac6214740369405257e2aca010c0170196000400196310036285c28e801d003221843c3800d003f01fc383861302f1007600b80cb0002000cb18801b142e147442e930d009600ac063815b0e05006600b80cb0002000cb18801b142e147442d884504aa00e400c83fb0096018c0154019800209540018039002e032cb18801b142e147442d88450032018c0234009805a379a001c01b002e277400e8001001205cc00d80170196003428c885f10c2202c42087870006011c0158987131216dc0eb808311ae00f400f9687042215041cb870d0bee02dc021940f29aa1de409a83568007005c0e98001001200740b9800300020024024401f81060362001c01701961464430878710b6211442f880b001a000c047801901061b0c94780dd014602d40cd80bb0e1e12b405783990c220f9c1a5838f117210d42974003802e032c28c8861111a216c422800d0b6e5b94b4385f90042060c0bf804b0006007c3bc92b91aca55d420684aa804316dcb4385f50bf21464430888d0832217c405808304220e5c0cd80b70e1e503c96492ae803b000400481730036005c065800d01f2073c07b8cc718c61b0c00e401f8b5e179430e401d845e012414b8415012e026c387401b803a005c000800d003e006c0108041018e00441238055011e01c42768bb704aa04742fc96870b42136c6c54041803a01fc0064021803a0084006401b803a003400d802180fe012a00dc011002e007c00d84df00020104065825513f6066c03e401b82e601540088bb70035007e0088041003e0074006807f0037000412a9631002e003404780c7043a04742fc898b0036553200fc01d094e005c0658001001a05cc03f8247030605fc047804b05ee051c18986c500aa2edc0018255023a1de429085f913161d7495c885b2d0e09042f285e315ca20742d387a917460f4200ec00d002e00740108011003e032c9f680411599008600e80c7001a007e1648044803b015400b801d0096339c430888d011e00040f0800d00222edc12a811d0bf2262c498801b811e169c02585e50466339c42f87d70306006c0a382f31416001c12b865b02360894147401b8fca0f0c00d8494803b000400b801d04aa0644078401d802e032c9f6800103c2148443080550f0e037405d801d19062edc5e0401d802e0a7c065805527da2edc05184df0e0d006e32787c6802f0004632848d0002005c00d800d00b631942db8067010607840108c970e6a235c63e97131776013400f801d04f20154004817300c21ae4a628b87176e13f2026cc6500125c9423d8067072a203c3c58797006f045402b401f802e192c00d800100ce31940108c97001a016c0f087352e262eec46b8c7d2912007400d8001002e019c6328021192e1384006805b03c21cd404185b700120d2c1798c4902b21b14af586eb1156202c1c88441072900760008cd680370004568830719ad005e0008017001a0b5400d801d03a60004ac795c110c21e1c42f8791001a00dc4c9899700b200f4647807f286a133c06c819f016e1c1c0298150803b017c035401b80161204000801780be3252004c1750516041a000c001001a002403f80f88013003404180e48003006c000805527920022000c09100aa1394006801d000216dc00d8009067a004400b874f205206241f583f90a4a1264139811d0db240ca00bc09100aa13cc27280df002e107407980910002006c004833d2d5211ac40c94c8802f03cc02a84e50036005c004400180aa006c000893715910006000802309c2007400d805502e6000401187350012024408a801f09ca01bc6318c610d86056c00b864b0951005e24c833d00ba005c60f80df26e1007e7df809304f24dd47eb401b80be31a400e805907f203d4064801e8013) (q (ReplayFast.packedGroup 3 0x3b4001801712ad002e00180ed0012006406880e3029a00a4177813680130c0c001c11f0006074400d80090e9e00740058173277e2b0408f8b6d124a249c008400b803a000c0e8811f277e002c47288e1154600461fc801280170064001801b0012007400f8021023e07449df80110d2e00541fc81571cee002c5b940158fe21e243f687910006005473b92bf073220b401b8b72802b1fbc44687f10f121fb43c88003023e00dc48e8921002a2dba010c11f03a24efc3f887890fda1e445578b7b07f200da00fc00303a20c0408f93bf0fe21e8400f8115270e2d4c17981ba803f00644b2401d8012006c00e893702c5) (ReplayFast.packedGroup 2 0x20b24000800705fa0032000c0030002001400740018012000c00c800101da2dd40118aa30052132a000c019023e00045d487410021000608f87350022000c17e800b00060bbc12280091552001c08982b301da000465c80bb172e025409840118016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34572 : (runProg 6 (evenMask 217) (s34572,get4 s34572 0) p34572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h42 h76 h84 h86 h88 h94 h100 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z6841 u104 104),(R u1 Z3 1)⟩,⟨Z924,(R Z4751 u84 84),(R Z7734 u104 104),Z924⟩,⟨(R Z2053 u38 38),Z5560,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6143 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u12 Z159 12),Z3811,(R Z7000 u70 70),(R u12 Z159 12)⟩,⟨Z1296,Z4879,Z1296,Z1296⟩,⟨Z2248,Z5730,Z2248,Z2248⟩,⟨(R u63 Z3036 63),Z6292,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4194 u84 84),(R Z7150 u118 118),(R u65 Z447 65)⟩,⟨(R u94 Z1539 94),Z5178,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2399 u106 106),Z5824,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3233 63),Z6587,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4518 u38 38),(R Z7287 u82 82),(R u94 Z703 94)⟩,⟨Z1832,(R (R Z5281 u38 38) u84 84),Z1832,Z1832⟩,⟨(R u49 Z2596 49),Z6015,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3380,Z6699,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3684,Z6862,(R u65 Z23 65)⟩,⟨Z980,(R Z4776 u84 84),(R Z7766 u118 118),Z980⟩,⟨(R Z2133 u106 106),Z5605,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2884 u24 24),Z6167,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7033 u70 70),(R u65 Z233 65)⟩,⟨Z1381,(R Z5062 u84 84),Z1381,Z1381⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R Z5755 u38 38) u100 100),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u28 Z3091 28),(R Z6336 u85 85),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4215 u84 84) u100 100),(R Z7170 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1606,(R Z5218 u84 84),Z1606,Z1606⟩,⟨Z2479,Z5855,Z2479,Z2479⟩,⟨(R u127 Z3254 127),Z6619,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4558 u100 100),Z7367,(R u15 Z737 15)⟩,⟨(R Z1893 u38 38),(R Z5305 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2647,(R Z6040 u70 70),Z2647,Z2647⟩,⟨Z3456,(R Z6725 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z6878,(R u1 Z41 1)⟩,⟨Z1174,Z4824,(R Z7797 u104 104),Z1174⟩,⟨(R u42 Z2151 42),Z5639,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2953 113),(R (R Z6205 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),Z7058,(R u79 Z328 79)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5113,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2341,(R Z5779 u100 100),Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R Z6444 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,(R Z7218 u82 82),(R u79 Z557 79)⟩,⟨Z1757,(R Z5239 u84 84),Z1757,Z1757⟩,⟨(R u49 Z2521 49),Z5915,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3272 63),(R (R Z6646 u104 104) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4614 u38 38),(R (R Z7454 u85 85) u104 104),(R u79 Z755 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5463,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2671,(R Z6079 u70 70),Z2671,Z2671⟩,⟨Z3521,Z6745,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R (R Z6901 u70 70) u82 82),(R u65 Z116 65)⟩,⟨Z1257,(R Z4860 u100 100),(R (R Z7828 u104 104) u118 118),Z1257⟩,⟨Z2217,(R Z5711 u100 100),Z2217,Z2217⟩,⟨Z2995,(R (R Z6227 u82 82) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u88 Z385 88),(R Z4121 u84 84),Z7106,(R u88 Z385 88)⟩,⟨(R Z1471 u30 30),(R Z5153 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u42 Z2367 42),(R Z5802 u38 38),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3177,Z6559,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),Z4409,(R (R Z7265 u82 82) u104 104),(R u15 Z632 15)⟩,⟨(R Z1814 u100 100),(R Z5262 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2541,Z5968,Z2541,Z2541⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z793 79),Z4692,(R Z7487 u85 85),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),Z5537,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6102 u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3591,Z6769,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z6845,(R u1 Z7 1)⟩,⟨Z940,(R Z4759 u38 38),Z7740,Z940⟩,⟨(R u42 Z2086 42),Z5573,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z2846 127),Z6148,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3823,(R (R Z7017 u70 70) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1303 28),Z4889,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5740,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u127 Z3050 127),(R Z6312 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R Z4199 u84 84),(R Z7154 u104 104),Z459⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5185,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5828,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6595 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,Z4535,(R (R Z7292 u82 82) u118 118),Z710⟩,⟨Z1836,(R Z5286 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2608 49),(R Z6022 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3397,Z6706,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z6866 u104 104),(R u65 Z27 65)⟩,⟨(R u28 Z990 28),(R Z4783 u84 84),(R Z7777 u104 104),(R u28 Z990 28)⟩,⟨(R u42 Z2138 42),(R Z5609 u100 100),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6174 u82 82) u85 85),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z258,Z3875,(R Z7040 u82 82),Z258⟩,⟨(R Z1390 u92 92),(R Z5069 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2300,(R (R Z5759 u38 38) u100 100),Z2300,Z2300⟩,⟨Z3105,(R Z6346 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4220 u38 38) u84 84),(R Z7175 u82 82),(R (R Z511 u76 76) u106 106)⟩,⟨(R u88 Z1652 88),(R Z5224 u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2499,Z5859,Z2499,Z2499⟩,⟨(R u127 Z3258 127),Z6627,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4574 u100 100),(R Z7380 u104 104),(R u79 Z743 79)⟩,⟨Z1899,(R Z5309 u84 84),Z1899,Z1899⟩,⟨Z2655,(R Z6062 u70 70),Z2655,Z2655⟩,⟨Z3467,(R Z6730 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z6883 u118 118),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4845,(R Z7802 u104 104),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2155 42),Z5659,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2961,(R Z6210 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z4000,Z7067,(R u79 Z341 79)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5138 u100 100),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2345,(R Z5783 u100 100),Z2345,Z2345⟩,⟨(R u63 Z3139 63),Z6539,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4348,(R Z7226 u82 82),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1763 u106 106),(R Z5244 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),Z5939,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z6652 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4628,(R Z7465 u85 85),(R u15 Z760 15)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5510,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2694 u100 100),(R Z6084 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,(R (R Z6749 u82 82) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R (R Z6912 u70 70) u82 82),(R u65 Z127 65)⟩,⟨Z1264,(R Z4865 u100 100),(R (R Z7832 u104 104) u118 118),Z1264⟩,⟨Z2224,(R Z5715 u100 100),Z2224,Z2224⟩,⟨Z3006,(R Z6232 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z408 1),Z4130,Z7133,(R u1 Z408 1)⟩,⟨Z1492,(R Z5157 u38 38),Z1492,Z1492⟩,⟨Z2378,(R Z5806 u38 38),Z2378,Z2378⟩,⟨Z3198,(R Z6564 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),Z4426,(R (R Z7273 u82 82) u104 104),(R u79 Z648 79)⟩,⟨Z1820,(R Z5266 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2545 49),Z5995,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,Z6679,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4699,Z7604,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2035,Z5541,Z2035,Z2035⟩,⟨(R Z2775 u22 22),Z6108,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3614,Z6775,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z6850,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z4766,(R (R Z7752 u104 104) u118 118),(R Z966 u84 84)⟩,⟨Z2096,Z5584,Z2096,Z2096⟩,⟨(R u127 Z2852 127),Z6155,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3831,(R (R Z7021 u70 70) u104 104),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u94 Z1320 94),Z4896,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2259,Z5746,Z2259,Z2259⟩,⟨(R u127 Z3061 127),(R (R Z6322 u85 85) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4206 u84 84),Z7158,(R u42 Z466 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5190,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5832,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6602 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4544,Z7329,(R u15 Z726 15)⟩,⟨Z1841,(R Z5290 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2622 113),Z6028,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R Z6711 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z6870,(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),Z4815,(R Z7781 u104 104),(R Z1048 u22 22)⟩,⟨(R u42 Z2142 42),(R Z5614 u100 100),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u49 Z2927 49),(R Z6194 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3880,(R (R Z7046 u82 82) u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 Z1396 28),Z5088,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2326,(R Z5764 u100 100),Z2326,Z2326⟩,⟨Z3114,Z6412,Z3114,Z3114⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4240 u84 84),(R Z7184 u82 82),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5230 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2504 u104 104),Z5866,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6634 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4600 u38 38),Z7389,(R u79 Z747 79)⟩,⟨Z1911,Z5418,Z1911,Z1911⟩,⟨Z2661,(R Z6067 u70 70),Z2661,Z2661⟩,⟨Z3493,Z6735,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3742,(R Z6893 u70 70),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4851,(R Z7820 u104 104),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2159 42),(R Z5669 u100 100),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2977 42),(R Z6215 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z353,(R Z4010 u100 100),(R Z7079 u85 85),Z353⟩,⟨(R u28 Z1412 28),Z5144,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2351,(R Z5787 u100 100),Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6546,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 Z587 12),Z4358,(R Z7252 u82 82),(R u12 Z587 12)⟩,⟨Z1787,(R (R Z5248 u84 84) u100 100),Z1787,Z1787⟩,⟨(R u113 Z2530 113),(R Z5955 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z6659,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4640,(R (R Z7469 u85 85) u104 104),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1998,Z5519,Z1998,Z1998⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6090 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3559,(R (R Z6757 u82 82) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R (R Z6925 u70 70) u104 104),Z141⟩,⟨Z1283,(R Z4870 u38 38),Z7839,Z1283⟩,⟨Z2236,(R Z5721 u38 38),Z2236,Z2236⟩,⟨(R Z3015 u106 106),Z6256,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4160,(R Z7138 u104 104),(R u1 Z423 1)⟩,⟨(R u94 Z1530 94),(R Z5162 u38 38),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2388,(R Z5810 u38 38),Z2388,Z2388⟩,⟨(R u94 Z3210 94),Z6570,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z669,Z4456,(R (R Z7277 u82 82) u104 104),Z669⟩,⟨Z1824,(R (R Z5271 u84 84) u100 100),Z1824,Z1824⟩,⟨(R u49 Z2549 49),Z6000,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z6684 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4712,(R Z7614 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,(R Z5547 u100 100),Z2039,Z2039⟩,⟨(R (R Z2779 u22 22) u38 38),Z6130,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3618,(R Z6783 u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z6855,(R u65 Z19 65)⟩,⟨Z973,(R Z4772 u84 84),Z7758,Z973⟩,⟨Z2121,(R Z5599 u38 38),Z2121,Z2121⟩,⟨Z2870,Z6160,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R Z7026 u70 70),(R u1 Z200 1)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4900,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2274,Z5750,Z2274,Z2274⟩,⟨Z3073,(R Z6328 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z4211 u84 84),Z7162,(R u42 (R u12 Z475 12) 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5212 u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2475,Z5836,Z2475,Z2475⟩,⟨(R u127 Z3250 127),Z6610,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4548,Z7357,(R u15 Z731 15)⟩,⟨Z1871,(R Z5300 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R (R Z6034 u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z6715 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z6874,(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),Z4820,Z7786,(R Z1153 u24 24)⟩,⟨(R u42 Z2146 42),(R Z5624 u38 38),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2943 113),(R Z6199 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,(R Z7050 u82 82),(R u15 Z305 15)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5105 u100 100),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2330,(R Z5774 u100 100),Z2330,Z2330⟩,⟨(R Z3121 u92 92),Z6436,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4250 u84 84),(R (R Z7194 u82 82) u85 85),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),Z5870,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z6639 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4606 u38 38),(R Z7422 u85 85),(R u79 Z751 79)⟩,⟨Z1920,(R Z5455 u38 38),Z1920,Z1920⟩,⟨Z2667,(R (R Z6074 u70 70) u104 104),Z2667,Z2667⟩,⟨Z3500,(R Z6741 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z6897 u70 70),(R u1 Z92 1)⟩,⟨Z1236,Z4856,(R Z7824 u104 104),Z1236⟩,⟨Z2191,Z5683,Z2191,Z2191⟩,⟨(R u42 Z2982 42),(R Z6220 u82 82),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R Z376 u24 24),Z4028,Z7098,(R Z376 u24 24)⟩,⟨Z1447,(R (R Z5148 u38 38) u100 100),Z1447,Z1447⟩,⟨Z2358,(R Z5792 u38 38),Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z6552,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4368,(R (R Z7258 u82 82) u104 104),(R u15 Z621 15)⟩,⟨Z1808,(R Z5256 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z5960,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,(R Z6666 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z768 15),Z4678,(R (R Z7473 u85 85) u104 104),(R u15 Z768 15)⟩,⟨Z2016,(R Z5532 u100 100),Z2016,Z2016⟩,⟨(R u49 Z2707 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3581,(R Z6761 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3795,(R (R Z6964 u70 70) u104 104),(R u12 Z152 12)⟩,⟨Z1288,(R Z4874 u38 38),(R Z7844 u118 118),Z1288⟩,⟨Z2241,Z5726,Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6280,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4176,(R Z7143 u118 118),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5167,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2395 u106 106),(R Z5814 u38 38),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u94 Z3219 94),(R Z6576 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4466,(R Z7282 u82 82),(R Z694 u30 30)⟩,⟨Z1828,(R (R Z5275 u84 84) u100 100),Z1828,Z1828⟩,⟨(R u113 Z2570 113),Z6007,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,Z6691,Z3372,Z3372⟩⟩,⟨⟨Z888,Z4722,Z7626,Z888⟩,⟨Z2049,(R Z5553 u38 38),Z2049,Z2049⟩,⟨(R u63 Z2814 63),Z6136,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,(R Z6788 u85 85),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z6842,(R u1 Z4 1)⟩,⟨Z935,Z4754,Z7735,Z935⟩,⟨(R Z2054 u38 38),Z5562,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6144 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z160,Z3813,(R (R Z7002 u70 70) u104 104),Z160⟩,⟨Z1297,Z4880,Z1297,Z1297⟩,⟨(R u12 Z2249 12),Z5731,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3037 63),(R Z6298 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4196 u84 84),Z7151,(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5179,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2400 u106 106),Z5825,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3234 63),Z6588,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,(R Z4520 u38 38),(R Z7289 u82 82),Z704⟩,⟨Z1833,(R (R Z5282 u38 38) u84 84),Z1833,Z1833⟩,⟨(R u49 Z2597 49),Z6016,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z6700,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3686,(R Z6863 u104 104),(R u65 Z24 65)⟩,⟨(R u28 Z984 28),(R Z4780 u84 84),Z7767,(R u28 Z984 28)⟩,⟨(R Z2134 u106 106),Z5606,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2885 u24 24),Z6168,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R (R Z7034 u70 70) u118 118),(R u65 Z238 65)⟩,⟨Z1382,(R (R Z5063 u84 84) u100 100),Z1382,Z1382⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5756 u38 38) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3092,(R Z6338 u85 85),Z3092,Z3092⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4216 u84 84) u100 100),Z7171,(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5220 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2492,Z5856,Z2492,Z2492⟩,⟨(R u127 Z3255 127),(R Z6622 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4560 u100 100),(R Z7370 u104 104),(R u15 Z739 15)⟩,⟨(R Z1894 u38 38),(R Z5306 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2652,(R (R Z6042 u70 70) u85 85),Z2652,Z2652⟩,⟨Z3458,(R Z6726 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,Z6880,(R u1 Z42 1)⟩,⟨(R Z1181 u85 85),Z4825,(R Z7798 u104 104),(R Z1181 u85 85)⟩,⟨(R u42 Z2152 42),Z5643,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2955 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3984 u84 84),(R Z7061 u104 104),(R u79 Z331 79)⟩,⟨(R u28 Z1405 28),Z5114,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2342,(R Z5780 u100 100),Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6448,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R (R Z7220 u82 82) u104 104),(R Z562 u76 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5241 u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2522 49),Z5931,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3273 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4616 u38 38),(R Z7460 u85 85),(R u79 Z757 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5499,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2673,(R Z6080 u70 70),Z2673,Z2673⟩,⟨Z3522,(R Z6746 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R (R Z6907 u70 70) u82 82),(R u65 Z117 65)⟩,⟨Z1259,(R Z4862 u100 100),(R Z7829 u104 104),Z1259⟩,⟨Z2218,(R Z5712 u100 100),Z2218,Z2218⟩,⟨Z2998,(R (R Z6228 u82 82) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z396 88),(R Z4122 u84 84),(R Z7130 u104 104),(R u88 Z396 88)⟩,⟨(R u94 Z1479 94),(R Z5154 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2372 u38 38),(R Z5803 u38 38),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3182,Z6560,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4411,(R Z7266 u82 82),(R u15 Z634 15)⟩,⟨(R Z1815 u100 100),(R Z5263 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2542 49),(R Z5970 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,Z6674,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z794 79),Z4694,(R Z7590 u104 104),(R u79 Z794 79)⟩,⟨(R Z2027 u104 104),Z5538,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2755,(R Z6103 u82 82),Z2755,Z2755⟩,⟨Z3595,Z6770,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z6846 u118 118),(R u1 Z8 1)⟩,⟨Z941,Z4763,(R Z7749 u104 104),Z941⟩,⟨(R u42 Z2087 42),Z5577,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z2847 127),Z6150,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3826,(R (R Z7018 u70 70) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z1304 28),Z4890,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u42 Z2256 42),Z5743,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3051 127),(R Z6316 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4200 u84 84),(R Z7155 u104 104),(R u12 Z462 12)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5186,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5829,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6596 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4536,(R Z7299 u85 85),(R u94 Z713 94)⟩,⟨Z1837,(R Z5287 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2609 49),(R Z6023 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,Z6707,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R (R Z6867 u104 104) u118 118),(R u65 Z28 65)⟩,⟨Z1037,Z4799,(R Z7778 u104 104),Z1037⟩,⟨(R u42 Z2139 42),(R Z5611 u100 100),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2912,(R (R Z6176 u82 82) u85 85),Z2912,Z2912⟩⟩,⟨⟨(R Z268 u22 22),Z3876,(R Z7043 u82 82),(R Z268 u22 22)⟩,⟨(R Z1392 u92 92),(R Z5070 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2316,(R (R Z5760 u38 38) u100 100),Z2316,Z2316⟩,⟨Z3108,(R Z6348 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z512,(R Z4224 u84 84),(R Z7178 u82 82),Z512⟩,⟨Z1659,(R (R Z5225 u84 84) u100 100),Z1659,Z1659⟩,⟨(R Z2501 u104 104),Z5863,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3259 127),Z6628,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4578 u100 100),(R (R Z7381 u104 104) u118 118),(R u79 Z744 79)⟩,⟨Z1900,(R Z5310 u84 84),Z1900,Z1900⟩,⟨Z2657,(R Z6063 u70 70),Z2657,Z2657⟩,⟨Z3488,(R Z6731 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R (R Z6884 u70 70) u82 82),(R u65 Z63 65)⟩,⟨(R u88 Z1216 88),Z4847,Z7808,(R u88 Z1216 88)⟩,⟨(R u42 Z2156 42),Z5661,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2965,(R Z6211 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4005,(R Z7073 u85 85),(R u79 Z344 79)⟩,⟨(R u28 Z1409 28),(R Z5139 u38 38),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2347,(R Z5784 u100 100),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z580 12),Z4350,(R Z7248 u82 82),(R u12 Z580 12)⟩,⟨Z1765,(R Z5245 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z5943,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z6654,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4632,(R (R Z7466 u85 85) u118 118),(R u15 Z761 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5511 u100 100),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2695 u84 84),(R Z6086 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3542,(R Z6751 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R (R Z6913 u70 70) u82 82),(R u65 Z128 65)⟩,⟨Z1265,(R Z4866 u100 100),Z7836,Z1265⟩,⟨Z2229,(R Z5716 u100 100),Z2229,Z2229⟩,⟨Z3009,(R Z6234 u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),Z4138,Z7134,(R u1 Z414 1)⟩,⟨(R Z1499 u85 85),(R Z5159 u38 38),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R Z5807 u38 38),Z2382,Z2382⟩,⟨(R Z3200 u30 30),Z6566,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4436 u38 38),(R (R Z7274 u82 82) u104 104),(R u79 Z657 79)⟩,⟨Z1821,(R Z5267 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z6680,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4700,(R Z7605 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2036,(R (R Z5542 u38 38) u100 100),Z2036,Z2036⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6110 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3615,Z6776,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z6851,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z4769 u84 84),(R Z7753 u104 104),(R Z967 u84 84)⟩,⟨Z2099,Z5585,Z2099,Z2099⟩,⟨Z2855,Z6156,Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3832,(R Z7023 u70 70),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u94 Z1321 94),Z4897,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u12 Z2260 12),Z5747,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3062 127),(R (R Z6323 u85 85) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4208 u84 84),Z7159,(R u12 Z471 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5208 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5833,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6603 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4545,Z7331,(R u15 Z727 15)⟩,⟨Z1842,(R Z5291 u84 84),Z1842,Z1842⟩,⟨(R u113 Z2623 113),(R Z6030 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,(R Z6712 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z6871,(R u65 Z34 65)⟩,⟨Z1129,(R Z4816 u100 100),Z7782,Z1129⟩,⟨(R u42 Z2143 42),(R Z5621 u38 38),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2930 49),(R Z6195 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3881,(R Z7047 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5091,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2327,(R Z5765 u100 100),Z2327,Z2327⟩,⟨Z3118,(R Z6423 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4242 u84 84),(R Z7185 u82 82),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2505 u104 104),Z5867,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3265 63),(R Z6635 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4601 u38 38),(R Z7395 u118 118),(R u79 Z748 79)⟩,⟨Z1912,Z5420,Z1912,Z1912⟩,⟨Z2664,(R Z6068 u70 70),Z2664,Z2664⟩,⟨Z3495,Z6738,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3746,(R (R Z6894 u70 70) u104 104),Z88⟩,⟨(R u88 Z1228 88),Z4853,(R (R Z7821 u104 104) u118 118),(R u88 Z1228 88)⟩,⟨(R u42 Z2160 42),(R Z5674 u38 38),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2978,(R Z6216 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z354,(R Z4014 u38 38),(R (R Z7080 u85 85) u118 118),Z354⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5145,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2352,(R Z5788 u100 100),Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6547,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4360,(R Z7254 u82 82),Z618⟩,⟨Z1788,(R (R Z5249 u38 38) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2531 113),(R Z5956 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z6660,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4642,(R (R Z7470 u85 85) u104 104),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2001,Z5521,Z2001,Z2001⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6091 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3560,(R Z6758 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3774,(R Z6929 u70 70),(R u12 Z146 12)⟩,⟨Z1285,(R Z4871 u38 38),(R Z7840 u118 118),Z1285⟩,⟨Z2237,(R Z5722 u38 38),Z2237,Z2237⟩,⟨(R Z3016 u106 106),Z6264,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,Z7139,(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5163 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2389,(R Z5811 u38 38),Z2389,Z2389⟩,⟨(R u94 Z3213 94),Z6571,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z671,Z4458,(R Z7279 u82 82),Z671⟩,⟨Z1825,(R (R Z5272 u84 84) u100 100),Z1825,Z1825⟩,⟨(R u49 Z2550 49),(R Z6002 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,Z6686,Z3353,Z3353⟩⟩,⟨⟨(R Z885 u22 22),Z4716,(R Z7615 u104 104),(R Z885 u22 22)⟩,⟨Z2040,(R Z5548 u100 100),Z2040,Z2040⟩,⟨Z2806,Z6131,Z2806,Z2806⟩,⟨Z3619,(R Z6785 u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R Z6856 u104 104),(R u65 Z20 65)⟩,⟨Z974,(R Z4773 u84 84),Z7760,Z974⟩,⟨Z2122,Z5600,Z2122,Z2122⟩,⟨Z2871,(R Z6162 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R Z7027 u70 70),(R u1 Z201 1)⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u106 106),Z5751,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3085,(R Z6330 u85 85),Z3085,Z3085⟩⟩,⟨⟨(R u42 Z478 42),(R Z4212 u84 84),(R Z7165 u118 118),(R u42 Z478 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5213 u38 38) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2476,Z5837,Z2476,Z2476⟩,⟨(R u127 Z3251 127),Z6611,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4552,Z7359,(R u15 Z732 15)⟩,⟨Z1886,(R Z5302 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2634 113),(R (R Z6035 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z6721 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z6875,(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),Z4821,Z7788,(R Z1154 u24 24)⟩,⟨(R u42 Z2147 42),Z5626,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u113 Z2946 113),(R Z6200 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3950,(R (R Z7051 u82 82) u118 118),(R u15 Z308 15)⟩,⟨(R u28 Z1401 28),(R Z5106 u38 38),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2338,(R Z5775 u100 100),Z2338,Z2338⟩,⟨(R Z3122 u92 92),Z6438,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4314,(R (R (R Z7195 u82 82) u85 85) u104 104),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z5872,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z6640 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4608 u38 38),(R Z7445 u85 85),(R u79 Z752 79)⟩,⟨Z1922,Z5460,Z1922,Z1922⟩,⟨Z2668,(R (R Z6075 u70 70) u104 104),Z2668,Z2668⟩,⟨Z3505,Z6742,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R Z6898 u70 70),(R u1 Z102 1)⟩,⟨Z1241,Z4857,(R (R Z7825 u104 104) u118 118),Z1241⟩,⟨Z2211,Z5702,Z2211,Z2211⟩,⟨(R u42 Z2984 42),(R Z6222 u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R Z377 u24 24),Z4032,(R Z7100 u104 104),(R Z377 u24 24)⟩,⟨Z1464,(R Z5149 u100 100),Z1464,Z1464⟩,⟨(R u42 Z2360 42),(R Z5793 u38 38),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3165 127),Z6555,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4370,(R Z7260 u82 82),(R u15 Z622 15)⟩,⟨Z1809,(R (R Z5258 u84 84) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2537 113),(R Z5962 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z6667 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),Z4680,(R Z7476 u85 85),(R u79 Z786 79)⟩,⟨Z2019,(R Z5533 u38 38),Z2019,Z2019⟩,⟨(R u49 Z2719 49),(R Z6098 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3582,(R (R Z6762 u82 82) u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z153,Z3799,(R Z6970 u70 70),Z153⟩,⟨(R u28 Z1290 28),(R Z4875 u38 38),(R Z7848 u118 118),(R u28 Z1290 28)⟩,⟨Z2242,Z5727,Z2242,Z2242⟩,⟨(R u63 Z3024 63),(R Z6286 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,Z7144,(R u65 Z440 65)⟩,⟨(R u94 Z1536 94),Z5168,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2396 u106 106),(R Z5815 u38 38),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u94 Z3222 94),Z6579,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4468,(R Z7283 u82 82),(R Z695 u30 30)⟩,⟨Z1829,(R (R Z5276 u84 84) u100 100),Z1829,Z1829⟩,⟨(R u113 Z2575 113),Z6008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,Z6692,Z3373,Z3373⟩⟩,⟨⟨(R Z889 u22 22),Z4724,Z7629,(R Z889 u22 22)⟩,⟨Z2050,(R Z5555 u38 38),Z2050,Z2050⟩,⟨(R u63 Z2815 63),Z6139,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,(R Z6790 u85 85),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z6843,(R u1 Z5 1)⟩,⟨Z936,Z4757,Z7736,Z936⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6146,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u12 Z161 12),Z3816,(R (R Z7009 u70 70) u104 104),(R u12 Z161 12)⟩,⟨Z1298,Z4881,Z1298,Z1298⟩,⟨(R u12 Z2251 12),Z5738,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u127 Z3045 127),(R Z6310 u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4197 u84 84),(R Z7152 u104 104),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5183,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2401,Z5826,Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z6591,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4524,(R (R Z7290 u82 82) u118 118),(R u94 Z707 94)⟩,⟨Z1834,(R (R Z5283 u38 38) u84 84),Z1834,Z1834⟩,⟨(R u49 Z2598 49),Z6019,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R Z6702 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z6864 u104 104),(R u65 Z25 65)⟩,⟨(R u28 Z985 28),(R Z4781 u84 84),(R Z7768 u118 118),(R u28 Z985 28)⟩,⟨Z2135,Z5607,Z2135,Z2135⟩,⟨(R u88 Z2892 88),(R Z6170 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3873,(R Z7035 u70 70),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1388 u92 92),(R (R Z5064 u38 38) u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R Z5757 u38 38) u100 100),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3099,(R Z6339 u85 85),Z3099,Z3099⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4217 u38 38) u84 84),(R Z7172 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5222 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2493,Z5857,Z2493,Z2493⟩,⟨(R u127 Z3256 127),(R Z6623 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4568 u100 100),(R Z7378 u104 104),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z5307 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2653,(R Z6050 u70 70),Z2653,Z2653⟩,⟨Z3460,(R Z6727 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z6881 u118 118),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4828 u100 100),(R Z7800 u104 104),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2153 42),Z5647,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2956 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,Z7062,(R u79 Z334 79)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5116,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2343,(R Z5781 u100 100),Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6535,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4336 u38 38),(R Z7222 u82 82),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5242 u84 84),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2524 49),Z5935,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R Z4620 u38 38),(R (R Z7461 u85 85) u104 104),Z758⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5506,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2678,(R Z6082 u70 70),Z2678,Z2678⟩,⟨Z3524,Z6747,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R (R (R Z6910 u70 70) u82 82) u104 104),(R u65 Z118 65)⟩,⟨Z1260,(R Z4863 u100 100),(R (R Z7830 u104 104) u118 118),Z1260⟩,⟨Z2219,(R Z5713 u100 100),Z2219,Z2219⟩,⟨Z3002,(R Z6230 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4123 u84 84),Z7131,(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1480 94),(R Z5155 u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2376,(R Z5804 u38 38),Z2376,Z2376⟩,⟨Z3188,(R Z6562 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z645 79),Z4420,(R Z7267 u82 82),(R u79 Z645 79)⟩,⟨Z1817,(R Z5264 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2543 49),Z5991,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6675,Z3324,Z3324⟩⟩,⟨⟨(R Z810 u76 76),Z4696,Z7594,(R Z810 u76 76)⟩,⟨(R Z2028 u104 104),Z5539,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2764,(R Z6104 u82 82),Z2764,Z2764⟩,⟨Z3596,(R Z6772 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,Z6847,(R u1 Z9 1)⟩,⟨(R Z964 u84 84),Z4764,(R Z7750 u104 104),(R Z964 u84 84)⟩,⟨(R u42 Z2089 42),Z5581,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2849 127),Z6151,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3829,(R (R Z7019 u70 70) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1308,Z4894,Z1308,Z1308⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5744,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u127 Z3056 127),(R Z6318 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z4202 u84 84),(R (R Z7156 u104 104) u118 118),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u94 Z1549 94),Z5187,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5830,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6599,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4538,(R Z7304 u85 85),(R u94 Z716 94)⟩,⟨Z1838,(R Z5288 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2610 49),(R Z6024 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3405,Z6708,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R Z6868 u104 104),(R u65 Z30 65)⟩,⟨Z1038,(R Z4803 u100 100),(R Z7779 u104 104),Z1038⟩,⟨(R u42 Z2140 42),(R Z5612 u100 100),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u49 Z2920 49),(R Z6182 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3878,(R Z7044 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1393,(R Z5071 u84 84),Z1393,Z1393⟩,⟨Z2318,(R Z5762 u100 100),Z2318,Z2318⟩,⟨Z3109,Z6410,Z3109,Z3109⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4232 u84 84),(R (R Z7181 u82 82) u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5226 u38 38) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2502 u104 104),Z5864,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6631 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4592 u38 38),(R Z7382 u104 104),(R u79 Z745 79)⟩,⟨Z1901,(R Z5311 u84 84),Z1901,Z1901⟩,⟨Z2658,(R Z6064 u70 70),Z2658,Z2658⟩,⟨Z3489,Z6732,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z6891 u70 70),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4849 u100 100),(R Z7818 u104 104),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2157 42),(R (R Z5663 u38 38) u100 100),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u42 Z2968 42),(R Z6212 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4007,(R Z7074 u85 85),(R u79 Z346 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5140,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2348,(R Z5785 u100 100),Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z6543 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4352,(R (R Z7250 u82 82) u104 104),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1770,(R Z5246 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2528 113),Z5951,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z6655,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4634,(R Z7467 u85 85),(R u15 Z762 15)⟩,⟨Z1977,(R Z5512 u38 38),Z1977,Z1977⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6087 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3553,(R Z6754 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R (R Z6914 u70 70) u82 82),(R u65 Z129 65)⟩,⟨Z1268,(R Z4867 u100 100),Z7837,Z1268⟩,⟨Z2230,(R Z5717 u38 38),Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z6242,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4145,(R Z7135 u118 118),(R u1 Z415 1)⟩,⟨(R u94 Z1527 94),(R Z5160 u38 38),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2383,(R Z5808 u38 38),Z2383,Z2383⟩,⟨(R Z3201 u30 30),Z6567,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),Z4440,(R (R Z7275 u82 82) u104 104),(R u79 Z659 79)⟩,⟨Z1822,(R (R (R Z5268 u38 38) u84 84) u100 100),Z1822,Z1822⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z6682 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4708,Z7611,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2037,(R Z5543 u100 100),Z2037,Z2037⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6112 u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3616,(R Z6777 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z6852,(R u1 Z16 1)⟩,⟨Z969,(R Z4770 u84 84),Z7754,Z969⟩,⟨Z2102,Z5586,Z2102,Z2102⟩,⟨Z2859,Z6158,Z2859,Z2859⟩⟩,⟨⟨Z194,Z3842,(R Z7024 u70 70),Z194⟩,⟨Z1324,Z4898,Z1324,Z1324⟩,⟨(R u12 Z2261 12),Z5748,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3063 127),(R (R Z6324 u85 85) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4209 u84 84),Z7160,(R u42 (R u12 Z472 12) 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z6607,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4546,(R Z7355 u104 104),(R u15 Z728 15)⟩,⟨Z1843,(R Z5298 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2624 113),(R Z6031 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R Z6713 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z6872 u118 118),Z35⟩,⟨Z1141,(R Z4817 u38 38),Z7783,Z1141⟩,⟨(R u42 Z2144 42),(R Z5622 u38 38),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2932 49),(R Z6196 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z3882,(R Z7048 u82 82),Z300⟩,⟨(R u28 Z1398 28),(R Z5093 u38 38),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2328,(R Z5766 u100 100),Z2328,Z2328⟩,⟨(R Z3119 u92 92),Z6430,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4246 u84 84),(R (R Z7186 u82 82) u118 118),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5232 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),Z5868,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z6636 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4602 u38 38),Z7396,(R u79 Z749 79)⟩,⟨Z1918,Z5427,Z1918,Z1918⟩,⟨Z2665,(R Z6070 u70 70),Z2665,Z2665⟩,⟨Z3496,Z6739,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R Z6895 u70 70),(R u1 Z90 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4854,(R Z7822 u104 104),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2162 42),(R Z5676 u38 38),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u42 Z2979 42),(R Z6218 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z364,(R Z4016 u38 38),(R Z7081 u85 85),Z364⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5146,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u42 Z2354 42),(R Z5790 u38 38),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3162 127),Z6548,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4362,(R (R Z7255 u82 82) u118 118),(R u15 Z619 15)⟩,⟨Z1789,(R Z5254 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2532 113),Z5958,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z6663,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4648,(R (R Z7471 u85 85) u104 104),(R u15 Z766 15)⟩,⟨Z2002,Z5528,Z2002,Z2002⟩,⟨Z2700,(R (R Z6094 u70 70) u118 118),Z2700,Z2700⟩,⟨Z3561,(R Z6759 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z147,Z3793,(R (R Z6936 u70 70) u85 85),Z147⟩,⟨Z1286,(R Z4872 u38 38),Z7841,Z1286⟩,⟨Z2238,(R Z5723 u38 38),Z2238,Z2238⟩,⟨(R Z3017 u106 106),(R Z6265 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z429,Z4172,Z7140,Z429⟩,⟨(R u94 Z1532 94),(R Z5164 u38 38),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2390,(R Z5812 u38 38),Z2390,Z2390⟩,⟨Z3215,Z6572,Z3215,Z3215⟩⟩,⟨⟨Z676,Z4460,(R Z7280 u82 82),Z676⟩,⟨Z1826,(R (R Z5273 u84 84) u100 100),Z1826,Z1826⟩,⟨(R u49 Z2551 49),(R Z6003 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z6687,Z3357,Z3357⟩⟩,⟨⟨(R Z886 u22 22),Z4718,(R (R Z7616 u104 104) u118 118),(R Z886 u22 22)⟩,⟨Z2047,(R Z5549 u100 100),Z2047,Z2047⟩,⟨(R u63 Z2808 63),Z6132,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,(R (R Z6786 u85 85) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z6857,(R u65 Z21 65)⟩,⟨(R u28 Z978 28),(R (R Z4774 u84 84) u100 100),(R Z7761 u118 118),(R u28 Z978 28)⟩,⟨(R Z2130 u106 106),Z5603,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2882 u24 24),(R Z6163 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R Z7030 u70 70),(R u1 Z211 1)⟩,⟨(R u28 Z1343 28),(R Z5058 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5752,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u28 Z3086 28),(R Z6331 u85 85),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z502,(R (R Z4213 u84 84) u100 100),Z7166,Z502⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5214 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,Z5853,Z2477,Z2477⟩,⟨(R u127 Z3252 127),Z6612,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4553 u38 38) u100 100),Z7361,(R u15 Z734 15)⟩,⟨Z1887,(R Z5303 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2635 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z6722 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z6876 u118 118),(R u1 Z39 1)⟩,⟨(R u88 Z1161 88),Z4822,Z7790,(R u88 Z1161 88)⟩,⟨(R u42 Z2148 42),Z5628,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2947 113),(R Z6203 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3954,(R Z7052 u82 82),(R u15 Z309 15)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5111,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2339,(R Z5777 u100 100),Z2339,Z2339⟩,⟨(R Z3123 u92 92),Z6439,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),Z4318,(R (R Z7199 u82 82) u85 85),(R u79 Z555 79)⟩,⟨Z1712,(R (R Z5237 u84 84) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z5883,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z6643 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4610 u38 38),(R (R Z7446 u85 85) u104 104),(R u79 Z753 79)⟩,⟨Z1923,Z5461,Z1923,Z1923⟩,⟨Z2669,(R (R Z6076 u70 70) u104 104),Z2669,Z2669⟩,⟨Z3506,Z6743,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z6899 u70 70) u118 118),(R u1 Z104 1)⟩,⟨Z1242,Z4858,(R Z7826 u104 104),Z1242⟩,⟨Z2212,(R (R Z5708 u38 38) u100 100),Z2212,Z2212⟩,⟨Z2987,(R Z6223 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R Z378 u24 24),Z4034,Z7102,(R Z378 u24 24)⟩,⟨Z1465,(R Z5151 u100 100),Z1465,Z1465⟩,⟨(R u42 Z2361 42),(R Z5794 u38 38),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3166 127),Z6556,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4377,(R Z7262 u82 82),(R u15 Z630 15)⟩,⟨(R Z1812 u100 100),(R (R Z5259 u38 38) u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2538 113),(R Z5963 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z6668 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z788 79),Z4684,(R (R Z7477 u85 85) u118 118),(R u79 Z788 79)⟩,⟨Z2022,Z5534,Z2022,Z2022⟩,⟨(R u113 Z2738 113),(R Z6099 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R Z6763 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3800,(R (R Z6994 u70 70) u104 104),(R u12 Z156 12)⟩,⟨(R u28 Z1291 28),Z4877,(R Z7852 u118 118),(R u28 Z1291 28)⟩,⟨(R u42 Z2243 42),Z5728,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3025 63),(R Z6288 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R Z7145 u104 104),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5169,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R Z2397 u106 106),(R Z5816 u38 38),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3224 u118 118),Z6583,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z696 u30 30),Z4498,(R Z7284 u82 82),(R Z696 u30 30)⟩,⟨Z1830,(R (R Z5277 u38 38) u84 84),Z1830,Z1830⟩,⟨(R (R Z2593 u82 82) u118 118),Z6011,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3375,(R Z6695 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z917,Z4728,Z7631,Z917⟩,⟨(R Z2051 u38 38),(R Z5556 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z2824 63),Z6140,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,Z6817,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z6844,(R u1 Z6 1)⟩,⟨Z939,(R Z4758 u100 100),Z7738,Z939⟩,⟨(R u42 Z2084 42),Z5572,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2841 127),Z6147,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z164,Z3817,(R (R Z7016 u70 70) u104 104),Z164⟩,⟨(R u28 Z1302 28),Z4882,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u42 Z2254 42),Z5739,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3049 127),(R Z6311 u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4198 u84 84),(R Z7153 u104 104),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5184,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5827,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6594 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4533,(R Z7291 u82 82),(R u94 Z709 94)⟩,⟨Z1835,(R (R Z5284 u38 38) u84 84),Z1835,Z1835⟩,⟨(R u49 Z2607 49),Z6020,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3395,(R Z6703 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z6865 u104 104),(R u65 Z26 65)⟩,⟨Z986,(R Z4782 u84 84),(R Z7776 u104 104),Z986⟩,⟨(R u42 Z2137 42),(R (R Z5608 u38 38) u100 100),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u88 Z2903 88),(R Z6172 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z249,Z3874,(R Z7037 u82 82),Z249⟩,⟨(R Z1389 u92 92),(R Z5065 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,(R (R Z5758 u38 38) u100 100),Z2295,Z2295⟩,⟨Z3100,(R (R Z6344 u85 85) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4219 u38 38) u84 84),(R (R Z7173 u82 82) u85 85),(R Z510 u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5223 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2496,Z5858,Z2496,Z2496⟩,⟨(R u127 Z3257 127),(R Z6624 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4570 u100 100),(R Z7379 u104 104),(R u79 Z742 79)⟩,⟨Z1897,(R Z5308 u84 84),Z1897,Z1897⟩,⟨Z2654,(R Z6051 u70 70),Z2654,Z2654⟩,⟨Z3465,(R Z6728 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z6882,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4838,(R (R Z7801 u104 104) u118 118),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2154 42),(R Z5653 u100 100),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2958 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,Z7065,(R u79 Z335 79)⟩,⟨(R u28 Z1407 28),Z5127,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2344,(R Z5782 u100 100),Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z6536,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4340,(R Z7224 u82 82),(R u28 (R u12 Z577 12) 28)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5243 u84 84),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2525 113),Z5938,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z6651 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4626,(R Z7463 u85 85),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5509,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2684,(R Z6083 u70 70),Z2684,Z2684⟩,⟨Z3525,(R Z6748 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R (R Z6911 u70 70) u82 82),(R u65 Z126 65)⟩,⟨Z1262,(R Z4864 u100 100),(R Z7831 u104 104),Z1262⟩,⟨Z2223,(R Z5714 u100 100),Z2223,Z2223⟩,⟨Z3004,(R Z6231 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z406,(R Z4124 u84 84),Z7132,Z406⟩,⟨(R u94 Z1483 94),(R Z5156 u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2377,(R Z5805 u38 38),Z2377,Z2377⟩,⟨Z3194,(R Z6563 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R (R Z7272 u82 82) u104 104),(R u79 Z646 79)⟩,⟨Z1819,(R Z5265 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2544 49),Z5992,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6676,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4697,Z7596,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z5540,Z2029,Z2029⟩,⟨(R Z2774 u38 38),Z6106,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3613,Z6774,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3660,(R Z6849 u104 104),(R u1 Z11 1)⟩,⟨(R Z965 u84 84),Z4765,(R Z7751 u104 104),(R Z965 u84 84)⟩,⟨(R u42 Z2090 42),Z5583,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z2850 127),Z6152,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3830,(R (R (R Z7020 u70 70) u104 104) u118 118),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1313 u30 30),Z4895,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5745,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u127 Z3057 127),(R Z6320 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,(R Z4204 u84 84),(R Z7157 u104 104),Z465⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5831,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z6600,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4540,(R Z7325 u104 104),(R Z719 u70 70)⟩,⟨Z1840,(R Z5289 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2621 113),Z6027,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,(R Z6710 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z6869,(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),Z4814,(R (R Z7780 u104 104) u118 118),(R Z1046 u22 22)⟩,⟨(R u42 Z2141 42),(R Z5613 u100 100),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2921 49),(R Z6184 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3879,(R Z7045 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u28 Z1395 28),(R Z5072 u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2319,(R Z5763 u100 100),Z2319,Z2319⟩,⟨Z3111,Z6411,Z3111,Z3111⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4236 u84 84),(R Z7183 u82 82),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5229 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2503,Z5865,Z2503,Z2503⟩,⟨(R u127 Z3261 127),(R Z6632 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4598 u38 38),Z7387,(R u79 Z746 79)⟩,⟨Z1905,(R Z5312 u84 84),Z1905,Z1905⟩,⟨Z2660,(R Z6066 u70 70),Z2660,Z2660⟩,⟨Z3491,(R Z6733 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z6892 u70 70),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4850 u38 38),(R Z7819 u104 104),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2158 42),(R Z5668 u100 100),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u42 Z2971 42),(R Z6214 u82 82),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z349,Z4008,(R (R Z7075 u85 85) u104 104),Z349⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5143,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u42 Z2349 42),(R Z5786 u100 100),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3152 127),(R Z6544 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4356,(R Z7251 u82 82),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1786,(R Z5247 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2529 113),(R Z5954 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),Z6656,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4636,(R (R Z7468 u85 85) u104 104),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1978,Z5517,Z1978,Z1978⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6088 u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3555,(R Z6755 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R (R Z6915 u70 70) u82 82) u118 118),(R u65 Z130 65)⟩,⟨Z1282,(R Z4868 u38 38),(R Z7838 u118 118),Z1282⟩,⟨Z2235,(R Z5719 u38 38),Z2235,Z2235⟩,⟨(R Z3014 u106 106),Z6255,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4156 u38 38),Z7136,(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5161 u38 38),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2384,(R Z5809 u38 38),Z2384,Z2384⟩,⟨Z3209,Z6568,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4452,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u79 Z660 79)⟩,⟨Z1823,(R (R Z5269 u84 84) u100 100),Z1823,Z1823⟩,⟨(R u49 Z2548 49),Z5999,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R Z6683 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4710,(R Z7612 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,(R Z5546 u100 100),Z2038,Z2038⟩,⟨(R (R Z2778 u22 22) u38 38),Z6120,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3617,Z6778,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z6853,(R u1 Z18 1)⟩,⟨(R u28 Z972 28),(R Z4771 u84 84),Z7756,(R u28 Z972 28)⟩,⟨Z2109,(R Z5598 u100 100),Z2109,Z2109⟩,⟨Z2860,Z6159,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z199 1),Z3847,(R (R Z7025 u70 70) u118 118),(R u1 Z199 1)⟩,⟨(R u94 Z1333 94),Z4899,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u12 Z2262 12),Z5749,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3071,(R Z6326 u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4210 u84 84),(R Z7161 u118 118),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5211 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z5835,Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z6608,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4547,Z7356,(R u15 Z730 15)⟩,⟨Z1844,(R Z5299 u84 84),Z1844,Z1844⟩,⟨(R u113 Z2632 113),(R Z6032 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R (R Z6714 u70 70) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z6873,(R u1 Z36 1)⟩,⟨Z1142,Z4818,Z7784,Z1142⟩,⟨(R u42 Z2145 42),(R Z5623 u38 38),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2940 113),(R Z6198 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3885,(R Z7049 u82 82),(R u15 Z302 15)⟩,⟨(R u28 Z1399 28),Z5104,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2329,(R Z5767 u100 100),Z2329,Z2329⟩,⟨(R Z3120 u92 92),Z6431,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4248 u84 84),(R Z7187 u82 82),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5233 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),Z5869,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6638 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4604 u38 38),(R Z7415 u85 85),(R u79 Z750 79)⟩,⟨Z1919,Z5429,Z1919,Z1919⟩,⟨Z2666,(R Z6071 u70 70),Z2666,Z2666⟩,⟨Z3498,Z6740,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R Z6896 u70 70),(R u1 Z91 1)⟩,⟨Z1235,Z4855,(R Z7823 u104 104),Z1235⟩,⟨Z2189,(R Z5678 u38 38),Z2189,Z2189⟩,⟨(R u42 Z2981 42),(R Z6219 u82 82),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z366,Z4020,Z7097,Z366⟩,⟨(R u28 Z1416 28),Z5147,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u42 Z2355 42),(R Z5791 u38 38),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3163 127),Z6551,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4366,(R Z7256 u82 82),(R u15 Z620 15)⟩,⟨Z1791,(R Z5255 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2533 113),Z5959,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),Z6664,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4676,(R (R (R Z7472 u85 85) u104 104) u118 118),(R u15 Z767 15)⟩,⟨Z2015,Z5529,Z2015,Z2015⟩,⟨(R u49 Z2706 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z6760 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z148,Z3794,(R (R Z6938 u70 70) u85 85),Z148⟩,⟨Z1287,(R Z4873 u38 38),(R Z7842 u118 118),Z1287⟩,⟨Z2240,(R Z5724 u38 38),Z2240,Z2240⟩,⟨Z3018,Z6276,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4174,Z7142,(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5166,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2394,(R Z5813 u38 38),Z2394,Z2394⟩,⟨(R u94 Z3216 94),(R Z6575 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z689,Z4462,(R (R Z7281 u82 82) u118 118),Z689⟩,⟨Z1827,(R (R Z5274 u84 84) u100 100),Z1827,Z1827⟩,⟨(R u113 Z2569 113),(R Z6004 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,Z6688,Z3359,Z3359⟩⟩,⟨⟨(R Z887 u22 22),Z4720,(R Z7617 u104 104),(R Z887 u22 22)⟩,⟨Z2048,(R Z5550 u100 100),Z2048,Z2048⟩,⟨(R u63 Z2811 63),Z6135,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,(R Z6787 u85 85),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z6858,(R u65 Z22 65)⟩,⟨(R u28 Z979 28),(R (R Z4775 u38 38) u84 84),Z7762,(R u28 Z979 28)⟩,⟨(R Z2131 u106 106),Z5604,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2883 u24 24),(R Z6164 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R Z7031 u70 70),(R u1 Z213 1)⟩,⟨Z1356,(R Z5059 u84 84),Z1356,Z1356⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5753 u38 38) u100 100),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u28 Z3087 28),(R Z6334 u85 85),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4214 u84 84) u100 100),(R Z7168 u118 118),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5217 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z5854,Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6616,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4554 u38 38) u100 100),(R Z7363 u104 104),(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),(R Z5304 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6038 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R (R Z6724 u70 70) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z6877,(R u1 Z40 1)⟩,⟨(R u88 Z1162 88),Z4823,Z7795,(R u88 Z1162 88)⟩,⟨(R u42 Z2150 42),Z5629,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2952 113),(R Z6204 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3979,Z7055,(R u15 Z320 15)⟩,⟨(R u28 Z1403 28),Z5112,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2340,(R Z5778 u100 100),Z2340,Z2340⟩,⟨Z3124,(R Z6443 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4320,(R Z7217 u82 82),(R u79 Z556 79)⟩,⟨(R Z1735 u38 38),(R (R Z5238 u38 38) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2518 49),Z5903,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R (R Z6645 u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4612 u38 38),(R Z7453 u85 85),(R u79 Z754 79)⟩,⟨Z1955,Z5462,Z1955,Z1955⟩,⟨Z2670,(R Z6078 u70 70),Z2670,Z2670⟩,⟨Z3517,Z6744,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z6900 u70 70),(R u65 Z115 65)⟩,⟨Z1256,(R (R Z4859 u38 38) u100 100),(R Z7827 u104 104),Z1256⟩,⟨Z2214,(R Z5709 u100 100),Z2214,Z2214⟩,⟨Z2992,(R (R Z6226 u82 82) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z379 u24 24),Z4042,Z7104,(R Z379 u24 24)⟩,⟨(R Z1470 u30 30),(R Z5152 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2364,(R Z5795 u38 38),Z2364,Z2364⟩,⟨Z3175,Z6558,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z631 15),Z4379,(R Z7264 u82 82),(R u15 Z631 15)⟩,⟨(R Z1813 u100 100),(R Z5260 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2540 113),(R Z5964 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z6671,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z792 79),Z4688,(R Z7483 u85 85),(R u79 Z792 79)⟩,⟨(R Z2024 u104 104),Z5536,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2743 113),(R Z6100 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z6764 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3810,(R Z6995 u70 70),(R u12 Z158 12)⟩,⟨(R u28 Z1292 28),Z4878,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5729,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u63 Z3030 63),Z6290,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,Z7149,(R u65 Z446 65)⟩,⟨(R u94 Z1538 94),Z5170,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2398,Z5823,Z2398,Z2398⟩,⟨(R u63 Z3232 63),Z6584,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4516 u100 100),(R Z7286 u82 82),(R Z697 u30 30)⟩,⟨Z1831,(R (R Z5279 u38 38) u84 84),Z1831,Z1831⟩,⟨Z2594,Z6012,Z2594,Z2594⟩,⟨Z3378,(R Z6696 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z922,Z4732,(R Z7632 u118 118),Z922⟩,⟨(R Z2052 u38 38),(R Z5558 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6142 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z6839,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34572 ok34572)
