import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s37714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 1044916484390027284) (lf 57349)) (node (lf 221207) (lf 1135007172595253302) (lf 945859283626115132) (lf 221207)) (node (lf 99740291233316286277107722) (lf 7896125300132025040954) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642341) (lf 1044942872669577284) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1188959098322862084) (lf 3424599) (lf 891803990382395428) (lf 1188959098322862084)) (node (lf 1908873) (lf 702645106632753168) (lf 990910679370924114) (lf 1908873)) (node (lf 1728595) (lf 1004418174752014344) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 14967046260) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570207763) (lf 10939293712) (lf 1062970465587003428) (lf 5570207763)) (node (lf 135802102669491) (lf 1008889885857529880) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 6936804508817045258248) (lf 8255332411) (lf 8255332411))) (node (node (lf 88520954912905) (lf 1135014318682636312) (lf 972886383109128242) (lf 88520954912905)) (node (lf 175925887434784) (lf 8265123215508996046876) (lf 175925887434784) (lf 175925887434784)) (node (lf 15101305049) (lf 860285396771553322) (lf 15101305049) (lf 15101305049)) (node (lf 8658034801) (lf 972868788372684812) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1138823) (lf 3359031) (lf 7748461254658811691028) (lf 1138823)) (node (lf 1826967) (lf 1135014320964337722) (lf 891820486144081988) (lf 1826967)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 122610043633734) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033385995) (lf 3514795) (lf 118759201587236) (lf 5033385995)) (node (lf 1548429) (lf 85769423388688) (lf 8707908158857985982556) (lf 1548429)) (node (lf 7852417093) (lf 1004384090159480844) (lf 7852417093) (lf 7852417093)) (node (lf 8389566579) (lf 630578717038575624) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677893651) (lf 107212584452112) (lf 882796794214907942) (lf 1677893651)) (node (lf 12416639129) (lf 7600977376260437671960) (lf 12416639129) (lf 12416639129)) (node (lf 6510321755) (lf 105014769303588) (lf 6510321755) (lf 6510321755)) (node (lf 68727732084845) (lf 972885280778911752) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 85769423708188) (lf 1062947376379822130) (lf 6107144219)) (node (lf 5167947781) (lf 1135007169977434158) (lf 5167947781) (lf 5167947781)) (node (lf 1925349) (lf 882810542271004722) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 8707691942095406694412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7748515297854340235284) (lf 2483134469)) (node (lf 15100813469) (lf 981897981551394894) (lf 8560280149878373056580) (lf 15100813469)) (node (lf 130305886871749) (lf 1135024762163953750) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 990902981514461258) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42332338626565) (lf 3285391) (lf 1044938474622779428) (lf 42332338626565)) (node (lf 11289920815357227327522) (lf 918836583665713168) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748167) (lf 891817738975625228) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 6936642379230459625480) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 123156241842192) (lf 801734199945347114) (lf 3691192343)) (node (lf 11584825526706189451290) (lf 9298275989428408090648) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8389369933) (lf 14967046180) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910140) (lf 945830696323792904) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15944730714125) (lf 113260637044782) (lf 8707755016679445807160) (lf 15944730714125)) (node (lf 15503909063) (lf 981902372551442478) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 945860937456959544) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 8707745985290935238668) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 8117513229723985657876) (lf 4764803079)) (node (lf 1368103) (lf 119859854573658) (lf 8707854103567829532742) (lf 1368103)) (node (lf 61028197556295) (lf 1004384089891045384) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1062964973599031378) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3187075) (lf 108859436351524) (lf 1140973575)) (node (lf 103366442500244) (lf 1135043453861691408) (lf 103366442500244) (lf 103366442500244)) (node (lf 16711885015) (lf 122605478903828) (lf 16711885015) (lf 16711885015)) (node (lf 13872528070710259417144) (lf 7231871349203642138632) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1044953872215113770) (lf 1253401)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 1004410480183771174) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105535) (lf 972858892767887372) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 138549404860462) (lf 7748515319844572790844) (lf 88521223348365)) (node (lf 15638143173) (lf 9150422830154240180278) (lf 15638143173) (lf 15638143173)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1062968268711362572) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 7231871355800711905300) (lf 548869)) (node (lf 10551960966120767406094) (lf 927843788759089210) (lf 118759873216572) (lf 10551960966120767406094)) (node (lf 129206375243915) (lf 9150503897146556252218) (lf 129206375243915) (lf 129206375243915)) (node (lf 1621361844068098148) (lf 1062972120760156228) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10268778631) (lf 3359067) (lf 828755793682972708) (lf 10268778631)) (node (lf 10994520702000933650442) (lf 918817891967762448) (lf 8560280157574954451026) (lf 10994520702000933650442)) (node (lf 7718264915) (lf 990896930509520904) (lf 7718264915) (lf 7718264915)) (node (lf 7852679251) (lf 120959097798748) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 112163272884259) (lf 129750157590564) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 6863008534118911098904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 118760074805268) (lf 138003542139091) (lf 138003542139091)) (node (lf 114248065300118170422165562) (lf 8117396129536604045320) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 119307280490633) (lf 878304192388087836) (lf 8560199075189475590194) (lf 119307280490633)) (node (lf 175930450837536) (lf 9298167905236374257692) (lf 175930450837536) (lf 175930450837536)) (node (lf 15101304993) (lf 891817740988891178) (lf 15101304993) (lf 15101304993)) (node (lf 1056881) (lf 972870987395973132) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1204363) (lf 3277113) (lf 828743703081713684) (lf 1204363)) (node (lf 1318945) (lf 981896882039767116) (lf 8560199085085080240196) (lf 1318945)) (node (lf 59929625468997) (lf 981896876469731404) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 1044943978019749958) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3228003) (lf 882806686598234148) (lf 11476770955)) (node (lf 129754989936780) (lf 102258474074128) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241689621) (lf 860278797688422412) (lf 6241689621) (lf 6241689621)) (node (lf 13724936103172250681444) (lf 7231754255613330292744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182728842672787832836) (lf 100066497314832) (lf 972892979373686822) (lf 10182728842672787832836)) (node (lf 136901614297241) (lf 918817894384107544) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869901) (lf 105015977410596) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 882780301540491272) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 1134992876326379548) (lf 972880885953560632) (lf 6107389979)) (node (lf 15369543813) (lf 102262098051118) (lf 15369543813) (lf 15369543813)) (node (lf 1925351) (lf 909832140035276850) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7748479264659274694668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 8707745989688981749780) (lf 4630814725)) (node (lf 303139) (lf 113262784806990) (lf 1044942873474957380) (lf 303139)) (node (lf 130305886871693) (lf 1135030259722092640) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 1062972121162809418) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797112474236461066) (lf 3457393) (lf 909834881834975268) (lf 9887797112474236461066)) (node (lf 12550856883) (lf 1135009369000722448) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 945860934504169484) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8117233999950018412552) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659591) (lf 13087146000) (lf 7453367404769078444074) (lf 5838659591)) (node (lf 103916399648923) (lf 927827290380156956) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 127556167467044) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060608667254972) (lf 118756383555592) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51129237020685) (lf 119857706909742) (lf 972892980581646392) (lf 51129237020685)) (node (lf 127008023044231) (lf 1135024762163740718) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 990896933730746424) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 8117459182130410602508) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 990910675210174484) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 123158389456992) (lf 972892981789605962) (lf 10847144907794593103878)) (node (lf 13893198023) (lf 860280996443275272) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 115456506323026) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3391869) (lf 1044946171204288548) (lf 5301985295)) (node (lf 12617973908) (lf 7526974227183351070744) (lf 12617973908) (lf 12617973908)) (node (lf 15101272217) (lf 1004396185324437524) (lf 15101272217) (lf 15101272217)) (node (lf 1153058410315186392) (lf 6936741458422261956616) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 31337759285257) (lf 918841536568459288) (lf 7748461271151486107698) (lf 31337759285257)) (node (lf 12685107357) (lf 7896125283639350624284) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 1004413778718703654) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 828739301008506892) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 878304194132918326) (lf 8707746011679214305340) (lf 103914386137229)) (node (lf 1908873) (lf 9150503894947532996662) (lf 1908873) (lf 1908873)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 990868891620835340) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 6936741465019331723284) (lf 155659)) (node (lf 1564833) (lf 1008908582051905594) (lf 8707908141265799938108) (lf 1564833)) (node (lf 8634058124478226456770) (lf 9150566947541339553850) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712016101) (lf 909835989198389318) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268778629) (lf 3490139) (lf 945849385739436068) (lf 10268778629)) (node (lf 15772115115) (lf 1008889885857349648) (lf 1044950570056351826) (lf 15772115115)) (node (lf 1089990970954113218) (lf 1062954524547579912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 1062977062656868447) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 119859854393379) (lf 7305757421183091310630) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 819738702581776408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1044957719029415956) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 7305757404690416893960) (lf 16980598971) (lf 16980598971))) (node (node (lf 7969714099905612644488) (lf 918841536836894748) (lf 945853786067976242) (lf 7969714099905612644488)) (node (lf 614467) (lf 837769590141796398) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1004418177033715754) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 801717707270930444) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3178813) (lf 7748479269057321205780) (lf 1597587)) (node (lf 6509830173) (lf 112157702848579) (lf 8117513256112264724548) (lf 6509830173)) (node (lf 12249124504285601153092) (lf 9298167931624653324364) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 1062972120894373958) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3211625) (lf 118759604289572) (lf 11476885643)) (node (lf 1360147563759878182) (lf 123151745138704) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1531274456344330260) (lf 860285394758287372) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 8121147479) (lf 8117197971152999383048) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657349) (lf 112161125400592) (lf 1062968270456193062) (lf 86321931657349)) (node (lf 16711622809) (lf 9298086838244058185752) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 108864469516324) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 972888579313844232) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 107214597963822) (lf 7453367412465659838520) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 1008918473160097838) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925315) (lf 1044940128856637490) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 8707709956493916209164) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8117459186528457113620) (lf 10000375941)) (node (lf 1368227) (lf 981902379597906006) (lf 972892981521170502) (lf 1368227)) (node (lf 15906611405) (lf 107764958093380) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845590604) (lf 118761350226002) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13758472331) (lf 3277173) (lf 1044942872669356068) (lf 13758472331)) (node (lf 16308986035) (lf 1008919572671741968) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 122610043158540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 846751500763168776) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 138546787147792) (lf 8707746001783609655338) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 1116978477548290076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 12818743332) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 8707908112678497615880) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 123151745310766) (lf 1062968271664152632) (lf 85837127537679366701088780)) (node (lf 1777863) (lf 1135026961187029038) (lf 1777863) (lf 1777863)) (node (lf 15906709733) (lf 1062972119954849848) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 8560199054298754662412) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 8707854076080038838292) (lf 13355835527)) (node (lf 15503515783) (lf 1135030264486920288) (lf 1062968272872112202) (lf 15503515783)) (node (lf 13893165199) (lf 882780300131205128) (lf 13893165199) (lf 13893165199)) (node (lf 16040943823) (lf 122610312216668) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 3539325) (lf 990907372917112868) (lf 9346855575561)) (node (lf 65424767508519) (lf 702645112269930520) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 8707628889501600137224) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345598996) (lf 981891931351760920) (lf 846774594265645106) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 9150503880653881835548) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 122610043371558) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 945832893064970252) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 963877534855512118) (lf 891816088097570876) (lf 6936696433977169445004)) (node (lf 50033081294923) (lf 9298122883533751631926) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 1004418178778546244) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 747678904554389524) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 972875385979420692) (lf 1138821)) (node (lf 1564827) (lf 1116994973108994106) (lf 972886384317087812) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1135009369001164858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 945864779774967878) (lf 1925227) (lf 1925227))) (node (node (lf 1812045835) (lf 3408225) (lf 828760191729549348) (lf 1812045835)) (node (lf 1400973) (lf 85764994203664) (lf 120960775520348) (lf 1400973)) (node (lf 8929206034056095482002) (lf 74774576095240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 129755190820972) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 138549404860483) (lf 972885282792177702) (lf 14161240211)) (node (lf 66524279136281) (lf 8264979098121896673304) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 105013293514772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 846751504521461768) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161560200) (lf 981891931620196380) (lf 118759202127922) (lf 7969822190145161560200)) (node (lf 1663171) (lf 981884780365135918) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1062954526829281322) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 7748461250260765179916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3326269) (lf 8707709960891962720276) (lf 1409359877)) (node (lf 270353) (lf 1135019264605519907) (lf 990910678431400004) (lf 270353)) (node (lf 14832738507) (lf 1008919573745631310) (lf 14832738507) (lf 14832738507)) (node (lf 16846250155) (lf 1004418179181199434) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3244397) (lf 101162854842404) (lf 1155085)) (node (lf 1466419) (lf 918834384642424848) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 846753702135431180) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798647) (lf 666607514057605128) (lf 7986798647) (lf 7986798647))) (node (node (lf 702645114753925252) (lf 117658683621392) (lf 8707908129171172032550) (lf 702645114753925252)) (node (lf 67624059232299) (lf 9150593950447406153752) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321693) (lf 115461539381284) (lf 6510321693) (lf 6510321693)) (node (lf 139105067180253) (lf 972892977360420872) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111115) (lf 107214866432046) (lf 8560172056890246201400) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 963883575726948398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 882810542673657912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 7748515293456293724172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3227975) (lf 8117477200926966628372) (lf 1105927)) (node (lf 160535408844834) (lf 1117010368419266646) (lf 990910678565617734) (lf 160535408844834)) (node (lf 121509793800333) (lf 630578720997998600) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 1004423677276291154) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758603405) (lf 3424633) (lf 945864778902454308) (lf 13758603405)) (node (lf 12685090995) (lf 1135026961187029008) (lf 12685090995) (lf 12685090995)) (node (lf 9076798001593970114710) (lf 1062926485121916940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 118756382900232) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159239) (lf 107212584632344) (lf 891806192492920874) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 819740901605031964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053652125) (lf 860285396503117862) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 6789068428839538032652) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 136347495284771) (lf 8707908139066776682552) (lf 85837127663781805736230924)) (node (lf 14564253833) (lf 136347495825454) (lf 14564253833) (lf 14564253833)) (node (lf 1892455) (lf 891817742196850748) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 8117513225325939146764) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 1062930883705405460) (lf 7305658333200028598407)) (node (lf 1908903) (lf 138549404860528) (lf 990902976481296458) (lf 1908903)) (node (lf 15101190349) (lf 909832137216704520) (lf 15101190349) (lf 15101190349)) (node (lf 70926084186217) (lf 129756869156972) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 127557845188644) (lf 1224996691971784712)) (node (lf 11437512781245968695318) (lf 837753097467314200) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 50033349713947) (lf 891794096455729172) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 972875385174114312) (lf 8389615723) (lf 8389615723))) (node (node (lf 84122774184073) (lf 107212585173016) (lf 8560172053591711318066) (lf 84122774184073)) (node (lf 16980091037) (lf 9150512887853136592924) (lf 16980091037) (lf 16980091037)) (node (lf 1585337444088922204) (lf 1062972118746890278) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067577) (lf 1062926485121433612) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 100066497790006) (lf 909830486607085628) (lf 8117414157133615890572)) (node (lf 50033081278475) (lf 9298167919530025418806) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 990899682979577924) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 882786895388770324) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1062930883167944724) (lf 90117)) (node (lf 221199) (lf 1135014320695902262) (lf 990910677894529084) (lf 221199)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621357445551800420) (lf 1044957722250641476) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1188963496369373188) (lf 3473751) (lf 118758396182564) (lf 1188963496369373188)) (node (lf 127555698213000) (lf 83565970915344) (lf 1044953874899468370) (lf 127555698213000)) (node (lf 6107619411) (lf 118760074706952) (lf 6107619411) (lf 6107619411)) (node (lf 1657395039200706664) (lf 1044956072647655516) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422740499) (lf 107212852977692) (lf 120954064437284) (lf 3422740499)) (node (lf 100617327796375) (lf 83570400280600) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 945860935041040404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266907) (lf 7231952413996934955016) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715631349909) (lf 89620667023388) (lf 8117459203021131530290) (lf 101715631349909)) (node (lf 175930450870328) (lf 9298140883638609985564) (lf 175930450870328) (lf 175930450870328)) (node (lf 141302345474265) (lf 882810541734133802) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034785) (lf 8117315066942334484492) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204359) (lf 3424567) (lf 972878684514353172) (lf 1204359)) (node (lf 1564815) (lf 927853684363739212) (lf 7748542345840383574084) (lf 1564815)) (node (lf 59929625469003) (lf 963882477960216652) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960491) (lf 990900782491205702) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 3539297) (lf 990889780730806308) (lf 5033517067)) (node (lf 1941693) (lf 1116978477548142608) (lf 1044956067614490716) (lf 1941693)) (node (lf 5570600981) (lf 105012755988492) (lf 5570600981) (lf 5570600981)) (node (lf 8389599349) (lf 6567671468958578475016) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 89620666875920) (lf 972886382303821862) (lf 1946329107)) (node (lf 16711622839) (lf 7896125281440327368728) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817037) (lf 122606955348004) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019261) (lf 8117450172732132589576) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959644179) (lf 107212853608476) (lf 7231970454783723536440) (lf 3959644179)) (node (lf 11953940561512599404548) (lf 918836583665713198) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 1004410480989077554) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 828739305035202572) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 972885281584218132) (lf 4630618117)) (node (lf 15100813465) (lf 1008919577168183374) (lf 8707854102468317904964) (lf 15100813465)) (node (lf 112713566560397) (lf 1008926170815397978) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 1044946177043005514) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143965709) (lf 3375473) (lf 1062952873400696868) (lf 42333143965709)) (node (lf 11289920813158002606098) (lf 1008908577555300368) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 1004411577950584844) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 7231790284410349322248) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 123158389325840) (lf 972878685990748202) (lf 5838675991)) (node (lf 11585104750433446281242) (lf 819740897712652316) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241755165) (lf 120959097602084) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606779068) (lf 990910674404868104) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 18143888187405) (lf 113254932701230) (lf 972888582535069752) (lf 18143888187405)) (node (lf 14430036103) (lf 1008923970718318638) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 1004418177973239864) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 882782500563746828) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 8560235087493820203028) (lf 2617434119)) (node (lf 30239724199943) (lf 1117012567442522202) (lf 990900777458040902) (lf 30239724199943)) (node (lf 43435743043599) (lf 105012487553032) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211051) (lf 1062964968028889170) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3219847) (lf 945866977925742628) (lf 3154255887)) (node (lf 12617973938) (lf 702645107840745496) (lf 12617973938) (lf 12617973938)) (node (lf 14564384921) (lf 860278798225293332) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710125199416) (lf 7305658325498614562824) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13745439023113) (lf 918817891967852568) (lf 1062968270724628522) (lf 13745439023113)) (node (lf 8389107741) (lf 837755300114546716) (lf 8389107741) (lf 8389107741)) (node (lf 1135028616763637916) (lf 891817740720455718) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 8117234002149041668108) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 138546787147822) (lf 972885284268572732) (lf 121506840682645)) (node (lf 15637979273) (lf 7896125297933001785398) (lf 15637979273) (lf 15637979273)) (node (lf 7449927719) (lf 891820484734795844) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 118756651991052) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 7748380189865518874644) (lf 90119)) (node (lf 1319067) (lf 927848738104918074) (lf 8560280145480326545468) (lf 1319067)) (node (lf 129207314800843) (lf 9298077849736501100602) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 107764958265412) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268778631) (lf 3391835) (lf 846770192460890148) (lf 10268778631)) (node (lf 10994736874783047434250) (lf 927825091356721168) (lf 8707854110164899299410) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 990866691188293640) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 120954064461916) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 112161125400643) (lf 7231889380094826070054) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7527091320773662916632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 122610043224084) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 8707691939896383438856) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428007061) (lf 918820090991108124) (lf 909824989048946738) (lf 119309428007061)) (node (lf 1597507) (lf 1116978477548830748) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 1004411579963850794) (lf 17248821465) (lf 17248821465)) (node (lf 1056865) (lf 7231925394598193938444) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335435) (lf 3359035) (lf 7231970434992514236436) (lf 1335435)) (node (lf 2214830105) (lf 1008918477656555596) (lf 8707773037675025088580) (lf 2214830105)) (node (lf 51132458639373) (lf 9298140910026889052236) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 1044943972181205062) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3309923) (lf 891813885987192868) (lf 13624254603)) (node (lf 25841409253391) (lf 112155286683664) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852498965) (lf 1004393985764278284) (lf 7852498965) (lf 7852498965)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 107214597963792) (lf 945847188998209574) (lf 86321931657363)) (node (lf 1515673) (lf 9150503878454858579992) (lf 1515673) (lf 1515673)) (node (lf 8389369947) (lf 107764957872164) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 7453376393276635529224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 8117414170323392626744) (lf 10537361555)) (node (lf 1026932878448541828) (lf 1116994970222805038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 945860937054306354) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 972880883000770572) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 882786898610257940) (lf 9463472261)) (node (lf 319523) (lf 1117005970372755534) (lf 1062957271984472132) (lf 319523)) (node (lf 14832738501) (lf 9298276029010826690656) (lf 14832738501) (lf 14832738501)) (node (lf 13429788193594314408036) (lf 111063493148746) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 945863679390810148) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1008918473160097808) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 945832893937762316) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 136350381572112) (lf 972885283060613162) (lf 5838921751)) (node (lf 138001394393259) (lf 963856087935991836) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890977949) (lf 127558314950692) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 8560280116893024223240) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 119859854393390) (lf 945857084602859576) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 1008926169741606958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 1044940129259290680) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 8707754992490189996044) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1044953870738718740) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 1117015863829921888) (lf 8117513259410799607882) (lf 10847144912192639614982)) (node (lf 16040714443) (lf 860285394489851912) (lf 16040714443) (lf 16040714443)) (node (lf 7449960527) (lf 122609640308818) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706443) (lf 3416479) (lf 1062960569982205988) (lf 13892706443)) (node (lf 1499191) (lf 7600761203478323494936) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 860285395295158292) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315186360) (lf 7231889363602151653384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31338296188937) (lf 927848735823216664) (lf 972878686527619122) (lf 31338296188937)) (node (lf 16980091067) (lf 8043699236229295472668) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 945860936248999974) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 882782497342259212) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 918841538581725238) (lf 882808888842813500) (lf 121506572181645)) (node (lf 15638143113) (lf 9298077847537477845046) (lf 15638143113) (lf 15638143113)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 8707908114877520871436) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 7231889370199221420052) (lf 548883)) (node (lf 1826977) (lf 1008913531397734458) (lf 1044938475428446268) (lf 1826977)) (node (lf 8043708269824413548682) (lf 1008908578629353530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016101) (lf 909835982755938374) (lf 16712016101) (lf 16712016101))) (node (node (lf 1122437) (lf 3539291) (lf 118758664650788) (lf 1122437)) (node (lf 15771984011) (lf 83570400100368) (lf 1062964968565866578) (lf 15771984011)) (node (lf 981902380672499858) (lf 1062924286098661384) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 127556167565416) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 123156241842243) (lf 972880884745601062) (lf 12013723795)) (node (lf 1515577) (lf 9297978751853001097240) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 1062954525352886292) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 972880882732335112) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969822190145161576596) (lf 927831143905607708) (lf 990910677223440434) (lf 7969822190145161576596)) (node (lf 680003) (lf 918834384642424878) (lf 680003) (lf 680003)) (node (lf 876645) (lf 118760074985514) (lf 876645) (lf 876645)) (node (lf 141304157634784) (lf 6936804511016068513804) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 972880883537641492) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 112163273179212) (lf 8560235113882099269700) (lf 2214797329)) (node (lf 12249052438445024641036) (lf 1117004865827897420) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 108864469893190) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3309929) (lf 990893079265738788) (lf 13624369291)) (node (lf 1360147563759878158) (lf 7516569616) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1531287651155066900) (lf 801717705861644300) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 8121147447) (lf 8559919828922833928200) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537345173) (lf 112163272884240) (lf 118758396821542) (lf 10537345173)) (node (lf 1531963) (lf 8265123213309972791320) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 122608834625572) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 8560199052099731406856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 102258474074147) (lf 7748515317645549535288) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 112157702848558) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925283) (lf 1062954527366152242) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 846753703544717324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 8707754996888236507156) (lf 13221601413)) (node (lf 1400995) (lf 1008923977362178134) (lf 8117513257211776352326) (lf 1400995)) (node (lf 14832738445) (lf 14497079391) (lf 14832738445) (lf 14832738445)) (node (lf 13429788193594314358860) (lf 118761349439570) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10537246853) (lf 3342709) (lf 1062957271447273508) (lf 10537246853)) (node (lf 16308920467) (lf 113257214492688) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 990896930777956364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 882780298319003656) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429659287) (lf 138551552344080) (lf 882798993238163498) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 1134992876326207516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 7785406500) (lf 139103322218701) (lf 139103322218701)) (node (lf 974959) (lf 1044909888126124040) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 123158389325870) (lf 118759604781112) (lf 85837127663781805736280084)) (node (lf 1908935) (lf 123152819290158) (lf 1908935) (lf 1908935)) (node (lf 15638241477) (lf 105015709433912) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 8707773006888699510796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 990873289667346452) (lf 11208417415)) (node (lf 1035927981061849222) (lf 136350381572208) (lf 118760812740682) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 1004410478170505224) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 127557845901416) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143082815497) (lf 3359103) (lf 1062964968028782628) (lf 18143082815497)) (node (lf 30239992635415) (lf 9150287705672744402968) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058409375531192) (lf 6936777487219280986120) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10330428896601853558792) (lf 1008895936929988632) (lf 7305793456577180106802) (lf 10330428896601853558792)) (node (lf 1548445) (lf 9298077833243826683932) (lf 1548445) (lf 1548445)) (node (lf 1827031) (lf 990896932522786854) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 118756651335692) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 981891933365026870) (lf 972888582803505212) (lf 8117414157133615939732)) (node (lf 58829174317131) (lf 8265123229802647207990) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 118760410701892) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 765693303332306964) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 801722105317441556) (lf 1204357)) (node (lf 1826971) (lf 1116999922454822970) (lf 8117459212916736180292) (lf 1826971)) (node (lf 1679437) (lf 9298276008120105762874) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1004418178912763974) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3440993) (lf 846774590507466788) (lf 2885787659)) (node (lf 1941675) (lf 837755296490422288) (lf 1062977069904658536) (lf 1941675)) (node (lf 6241804357) (lf 122604674252808) (lf 6241804357) (lf 6241804357)) (node (lf 16309182643) (lf 129750157590623) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 83565232717840) (lf 8117450189224807006246) (lf 14161436819)) (node (lf 8120639513) (lf 837753101091291160) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029609626) (lf 122605479559188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 7305793433487435923464) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 8560280139982768406578) (lf 1269787)) (node (lf 1728707) (lf 1008906378532012078) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1062972119015325738) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 972878683977482252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 846758101591228436) (lf 2483101701)) (node (lf 6509830161) (lf 1135019267223158860) (lf 1044953873959944260) (lf 6509830161)) (node (lf 15906480331) (lf 9298167932724164952142) (lf 15906480331) (lf 15906480331)) (node (lf 15772246187) (lf 118760813355082) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3260781) (lf 882808885621522468) (lf 15944059559947)) (node (lf 32439284424723) (lf 1008906378532012048) (lf 32439284424723) (lf 32439284424723)) (node (lf 12617996332616565440534) (lf 882810539720867852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 117660831105040) (lf 1062940779310055462) (lf 1237015)) (node (lf 32439015923739) (lf 9298167903037351002136) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 122609640030244) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224653533) (lf 8117513223126915891208) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698373275) (lf 112161125400622) (lf 8707746009480191049784) (lf 14698373275)) (node (lf 14430101703) (lf 981897974504865838) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 1004410481391730744) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 972885281047347212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 8560199058696801173524) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1135024766928781398) (lf 1044953874094161990) (lf 1315106069256880132)) (node (lf 130305886822541) (lf 1004379691844468744) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 1044950575089516626) (lf 15906676941) (lf 15906676941))) (node (node (lf 918820095354028164) (lf 3449251) (lf 118760543928356) (lf 918820095354028164)) (node (lf 12416606357) (lf 1117015860944044048) (lf 12416606357) (lf 12416606357)) (node (lf 15101272279) (lf 105012756643852) (lf 15101272279) (lf 15101272279)) (node (lf 13872528070710259515496) (lf 990866690986508296) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642887) (lf 819744752580083736) (lf 8560199070791429079082) (lf 14429642887)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 1004400584578973734) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105591) (lf 6936642381429482881036) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 136347495456814) (lf 1062950674914705464) (lf 86322065875085)) (node (lf 1777861) (lf 138546787516462) (lf 1777861) (lf 1777861)) (node (lf 7449944167) (lf 1004413780195098684) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 945832895347048460) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3539285) (lf 765703198936973348) (lf 1122313)) (node (lf 12416508041) (lf 138551552344176) (lf 8707908148962381332554) (lf 12416508041)) (node (lf 1843407) (lf 1004413776705437704) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 129756868477023) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971768328) (lf 3473791) (lf 129756868476964) (lf 1224996691971768328)) (node (lf 11437512781245968597014) (lf 918817891967942680) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 67626072629275) (lf 1004411578487455764) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615707) (lf 8560090965708674318344) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462613) (lf 1116982327987077144) (lf 8707746006181656166450) (lf 101715094462613)) (node (lf 1564859) (lf 8265105201110486532124) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 105014501474342) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 76973598867468) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 107214598438966) (lf 972892980850081852) (lf 270363)) (node (lf 99740291233317385855918146) (lf 1116992771199991862) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9076870068535266164902) (lf 990899676537126980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 891794094777729044) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 81371645378580) (lf 155653)) (node (lf 778267) (lf 918836589504331834) (lf 1044953873423073340) (lf 778267)) (node (lf 120410416455883) (lf 8265060181606887161914) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598311524) (lf 1062957277017636932) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1188963496839159814) (lf 3490135) (lf 1044926379994693668) (lf 1188963496839159814)) (node (lf 1400875) (lf 819738698689216528) (lf 1062968273408983122) (lf 1400875)) (node (lf 7718232147) (lf 118756383383560) (lf 7718232147) (lf 7718232147)) (node (lf 1990771) (lf 1062970471157170268) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 13086605347) (lf 1062977062656868388) (lf 3422773267)) (node (lf 135801968418983) (lf 1116976278525034520) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825607806998102042) (lf 945837291984273428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255266875) (lf 7748461248061741924360) (lf 8255266875) (lf 8255266875))) (node (node (lf 119307817394325) (lf 107212853067804) (lf 972888582132416562) (lf 119307817394325)) (node (lf 1441222253529727008) (lf 1008892085954936860) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 123709890961569) (lf 882798991828877354) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056889) (lf 747674511742386188) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1335431) (lf 3473719) (lf 8117396136133673811988) (lf 1335431)) (node (lf 1826959) (lf 927853686511222860) (lf 972888583340376132) (lf 1826959)) (node (lf 51132458688525) (lf 9298122895628379537484) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255266891) (lf 990900776048754758) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 3162467) (lf 97864319909924) (lf 9597722763)) (node (lf 1941645) (lf 1134992876326060048) (lf 1062970466124005468) (lf 1941645)) (node (lf 7852417045) (lf 76972189581324) (lf 7852417045) (lf 7852417045)) (node (lf 8121131109) (lf 6789032397843495747592) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946361877) (lf 107212852920336) (lf 8117459196424061763622) (lf 1946361877)) (node (lf 12416639129) (lf 8043699234030272217112) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 105015306240036) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 8560172030501967134728) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107127827) (lf 1116999920441557020) (lf 7453331383668640809016) (lf 6107127827)) (node (lf 15369609413) (lf 927843783054671918) (lf 15369609413) (lf 15369609413)) (node (lf 1876163) (lf 891817741525762098) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 7231970430594467725324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8117450179329202356244) (lf 2483200005)) (node (lf 123156108116120) (lf 1008919579315667022) (lf 990899677946413124) (lf 123156108116120)) (node (lf 130306960629963) (lf 9298167939321234718810) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930661) (lf 1062960575552520266) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3408241) (lf 103361878130724) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 102262098051088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 909832137485139980) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 7748299118475156291592) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 10939662352) (lf 7231970447087142141994) (lf 3691175955)) (node (lf 11585104750433446215706) (lf 837755296490569756) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8389369885) (lf 120952655151140) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 1044953869933412360) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537319477261) (lf 113262784528430) (lf 8117477220718175928376) (lf 33537319477261)) (node (lf 127008023109831) (lf 117655261069358) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 118760075100216) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 7453376395475658784780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 8707809040083765051412) (lf 4765048839)) (node (lf 56628540203047) (lf 1135026965952036954) (lf 8707908146763358076998) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 122604673597448) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 1062972121699680338) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3244411) (lf 118760812396580) (lf 5301739535)) (node (lf 12349489300) (lf 6715317487938654404632) (lf 12349489300) (lf 12349489300)) (node (lf 136903762043033) (lf 1004393986301149204) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956185305) (lf 972868788104249352) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31337759301641) (lf 918823944382414872) (lf 118758665257002) (lf 31337759301641)) (node (lf 1423205656064114716) (lf 9150422815860589019164) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135030266232406172) (lf 1004411579695415334) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 138551552344110) (lf 8117450201319434911804) (lf 121506840682637)) (node (lf 1908953) (lf 8265060179407863906358) (lf 1908953) (lf 1908953)) (node (lf 7986798631) (lf 1004411581708681284) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 8560280119092047478796) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 972868788909555732) (lf 155655)) (node (lf 1319063) (lf 963877535123947578) (lf 8707854098070271393852) (lf 1319063)) (node (lf 120410416439435) (lf 9150512904345811009594) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016103) (lf 107759924928580) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122439) (lf 3440987) (lf 882798990016725028) (lf 1122439)) (node (lf 10994736881380117200906) (lf 963853888912556048) (lf 990907374527807570) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 1044940126038065160) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 122610311397468) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 113260637044803) (lf 972875387187380262) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7600878297068635340824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 1004423673115541524) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 828737106011947016) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428072601) (lf 918823944650850332) (lf 972892980178993202) (lf 119309428072601)) (node (lf 565315) (lf 1134992876326748188) (lf 565315) (lf 565315)) (node (lf 15101272225) (lf 909832139498405930) (lf 15101272225) (lf 15101272225)) (node (lf 17249050873) (lf 972875385442549772) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3391803) (lf 7305757411287486660628) (lf 1597579)) (node (lf 2214830097) (lf 1008918479804039244) (lf 909834884653596740) (lf 2214830097)) (node (lf 59928551661581) (lf 1008918474234003532) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1062958376529264710) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3342691) (lf 909828284765110308) (lf 11476787339)) (node (lf 61026049810471) (lf 117653515911184) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852302357) (lf 860280996711710732) (lf 7852302357) (lf 7852302357)) (node (lf 8121147507) (lf 7748263089678137262088) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268876947) (lf 102265520603152) (lf 990910676418134054) (lf 10268876947)) (node (lf 2039993) (lf 9298077831044803428376) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 107758515421220) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 972886380290555912) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 100059182383139) (lf 8707709980683172020280) (lf 10537361547)) (node (lf 1630279) (lf 1135009369000722478) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 118760075051058) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 8117414146134136815628) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7748524305053594992660) (lf 10000343173)) (node (lf 352291) (lf 1135020366734786638) (lf 972888583474593862) (lf 352291)) (node (lf 15906480325) (lf 1135043453861691504) (lf 15906480325) (lf 15906480325)) (node (lf 13429734148749317144652) (lf 111058459811914) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474236461060) (lf 3506545) (lf 118760409694244) (lf 9887797112474236461060)) (node (lf 16308953267) (lf 1117004865827602448) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 118760074739724) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 666607519426314248) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 136352529055760) (lf 8117450191423830261802) (lf 10268893331)) (node (lf 102816351084699) (lf 1008892084880785436) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 129755190755364) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056879) (lf 8707854069482969071624) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 123151745138723) (lf 990910677626093624) (lf 51131384569869)) (node (lf 1630405) (lf 119854284357678) (lf 1630405) (lf 1630405)) (node (lf 7852564517) (lf 1062954527768805432) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 972888579582279692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 1062968269248233492) (lf 13355786375)) (node (lf 12282290311) (lf 1117015865977405536) (lf 990910678834053194) (lf 12282290311)) (node (lf 13893197967) (lf 860288693024784392) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 120960776134748) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 3441021) (lf 111058459639844) (lf 13892706439)) (node (lf 31339772796967) (lf 8043483061248158040088) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 1004400583371014164) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315055288) (lf 7453250292487068925960) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84626873552489231146975240) (lf 963859940656201752) (lf 7231970451485188653106) (lf 84626873552489231146975240)) (node (lf 12685107357) (lf 8265060165114212745244) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 1004418176765280294) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 891789696731217932) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730837) (lf 927841589735833654) (lf 972886383780216892) (lf 121508719730837)) (node (lf 1044953874094915720) (lf 9150512902146787754038) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638257863) (lf 945863686705791044) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 1044912087149379596) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 972870987932844052) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 102265521045562) (lf 7453376426261984362564) (lf 1269911)) (node (lf 8634004080183119200394) (lf 9298167921729048674362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908965) (lf 1004413780866187334) (lf 1908965) (lf 1908965))) (node (node (lf 1253513) (lf 3318163) (lf 1044928579017981988) (lf 1253513)) (node (lf 1053944578863022218) (lf 1116976278524854288) (lf 1044956074325377116) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 1062972116733624328) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 127551134302303) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 10939662403) (lf 7305793449980110340134) (lf 14161207443)) (node (lf 3825655833) (lf 7527109335172172431384) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675210) (lf 1062930883168428052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 8117414143935113560072) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 927848736091652124) (lf 1044953872751984690) (lf 7969822186296669536392)) (node (lf 1614019) (lf 927841584031383598) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1004423674591936554) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3277117) (lf 8117414150532183326740) (lf 1089541)) (node (lf 270361) (lf 1117004865827602499) (lf 8707809066472044118084) (lf 270361)) (node (lf 12249124496039062568972) (lf 1135019264605814860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 108859436556358) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3342697) (lf 1044936275599491108) (lf 13624500363)) (node (lf 1360147563759845390) (lf 136347495284752) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1531287651154952212) (lf 860288693293219852) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 7986896983) (lf 8707493781512778776584) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876933) (lf 113260637044752) (lf 8707854085975643488294) (lf 10268876933)) (node (lf 33539064487979) (lf 9298140881439586730008) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 111063492804644) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658288700) (lf 8707773004689676255240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 102265520603182) (lf 972885284000137272) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 1117004865827602478) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990851) (lf 1062972119552196658) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 891794097865015316) (lf 13221666949)) (node (lf 1466531) (lf 117658683834454) (lf 8707809067571555745862) (lf 1466531)) (node (lf 15906480269) (lf 12818743391) (lf 15906480269) (lf 15906480269)) (node (lf 16980484331) (lf 122610043732050) (lf 16980484331) (lf 16980484331))) (node (node (lf 112710479093893) (lf 3252619) (lf 107759924707364) (lf 112710479093893)) (node (lf 133603213598867) (lf 1135020364117164048) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 1044940126306500620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122665) (lf 909801896485879816) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 878287699444989976) (lf 972886382572257322) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 7527091322972686172188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890863261) (lf 14966226980) (lf 123709890863261) (lf 123709890863261)) (node (lf 909407) (lf 1062924286635638792) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 10939662382) (lf 8707854095871248138296) (lf 85837127663781805736280076)) (node (lf 1630345) (lf 1117015860944044078) (lf 1630345) (lf 1630345)) (node (lf 15906676933) (lf 122607895478328) (lf 15906676933) (lf 15906676933)) (node (lf 3473689) (lf 909804098328018956) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 8707908119275567382548) (lf 13355901063)) (node (lf 1515687) (lf 136347495825475) (lf 8560280153176907939914) (lf 1515687)) (node (lf 8781650092016033906830) (lf 891817738707189768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 127557845188703) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 115456506216484) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 9297861658262689251352) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 1004410478975811604) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 7231925392399170682888) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 1008913529116033048) (lf 972885283597484082) (lf 10330428900450345598984)) (node (lf 2072765) (lf 8265069172313467502620) (lf 2072765) (lf 2072765)) (node (lf 1827023) (lf 1044940128051331110) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 990868890009763852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 1008906383028650038) (lf 8117477222917199183932) (lf 8117414157133615939724)) (node (lf 43435877294091) (lf 1008906379606097974) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577781959) (lf 118760409915460) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 828743699055018004) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 7231952420594004721684) (lf 1335429)) (node (lf 1237135) (lf 1135009371618508858) (lf 8560181070686570725444) (lf 1237135)) (node (lf 51132458688581) (lf 8043708269816829296716) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255283307) (lf 118760544919622) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3473761) (lf 882803388063301668) (lf 5033271307)) (node (lf 12684976269) (lf 918820090991050768) (lf 127557845287016) (lf 12684976269)) (node (lf 7852499027) (lf 860268902083624972) (lf 7852499027) (lf 7852499027)) (node (lf 1126035163082014898) (lf 129757338304620) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1220629) (lf 89620398407696) (lf 8560172046994641551398) (lf 1220629)) (node (lf 1405189058262908952) (lf 9150422813661565763608) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224371956382669815962) (lf 105014500835364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 7453367386077380771848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 1008913529384468508) (lf 990889782341763122) (lf 1946378259)) (node (lf 1613893) (lf 100063074762798) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 105014769909802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 8117396131735627300876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 794657) (lf 1135019269370642508) (lf 1062968272469459012) (lf 794657)) (node (lf 13758980237) (lf 1008923971792142422) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234301610) (lf 118760812568650) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626571) (lf 3309933) (lf 118759872757796) (lf 42332338626571)) (node (lf 63225878470707) (lf 1116992771199516688) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 882782499154460684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 6272559592575707807752) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677910035) (lf 119857706909712) (lf 7231925411090868355114) (lf 1677910035)) (node (lf 67623924949035) (lf 1116976278525575192) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 14497079332) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104127525053) (lf 8560235080896750436360) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8043618171440365453450) (lf 112163272884270) (lf 882806689819557944) (lf 8043618171440365453450)) (node (lf 15503843527) (lf 1117005965339246638) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 891817741928415288) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 8117450174931155845132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 8707773011286746021908) (lf 1543577607)) (node (lf 1315106069256880132) (lf 1008926176385433690) (lf 1062968272603676742) (lf 1315106069256880132)) (node (lf 8707854107422429315212) (lf 860268901815189512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 1044950569250971730) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 3506553) (lf 990900775847247908) (lf 1171471)) (node (lf 12685041813) (lf 1135030259721961488) (lf 12685041813) (lf 12685041813)) (node (lf 136904298930391) (lf 76973599350796) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259515448) (lf 1044909887320260616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429905047) (lf 878301993096364056) (lf 972892979642122282) (lf 14429905047)) (node (lf 4094124061) (lf 9297978754052024352796) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197264028) (lf 882810541465698342) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105583) (lf 7231790286609372577804) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 136352529055790) (lf 7305793462074738245692) (lf 121506572230805)) (node (lf 1908933) (lf 1135043453861691438) (lf 1908933) (lf 1908933)) (node (lf 7986815079) (lf 945860937725395004) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 990910674673303564) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 828753594659684388) (lf 13745036271623)) (node (lf 1515657) (lf 1135043456478969976) (lf 1044946172009840714) (lf 1515657)) (node (lf 1843405) (lf 945860934235734024) (lf 1843405) (lf 1843405)) (node (lf 1657386792662171752) (lf 129757339123820) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 3506559) (lf 14496464932) (lf 1204243)) (node (lf 11437512780695877238806) (lf 963853888912736280) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 909832138022010900) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 8707664918298619166728) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507029) (lf 1116999920173121560) (lf 882803391284674610) (lf 119307280507029)) (node (lf 1564855) (lf 963856089681149980) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695200) (lf 91267250511910) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 7231871351402665394188) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 1116992774085738550) (lf 8117513251714218213436) (lf 270359)) (node (lf 99739700883462732043010058) (lf 9298276005921082507318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 1004423676336767044) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 945837291111481364) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 6936723450620822208532) (lf 286725)) (node (lf 188431) (lf 918841538850160698) (lf 1062968271932588092) (lf 188431)) (node (lf 120410282221707) (lf 918836586081779770) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361844068098150) (lf 1062957271447494724) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1188963496839159812) (lf 3539287) (lf 91267250044964) (lf 1188963496839159812)) (node (lf 58827831894059) (lf 837753097467133968) (lf 118761349611602) (lf 58827831894059)) (node (lf 5839151123) (lf 122610043125768) (lf 5839151123) (lf 5839151123)) (node (lf 8255348851) (lf 1062970465587028060) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570256915) (lf 107214866432035) (lf 127551134302244) (lf 5570256915)) (node (lf 135801968418967) (lf 1134990677302951960) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439179) (lf 1004418175557320724) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 972878683709046792) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 878301993364799516) (lf 8117477217419641045042) (lf 101715094446217)) (node (lf 175930450870304) (lf 9150593952646429409308) (lf 175930450870304) (lf 175930450870304)) (node (lf 17248821469) (lf 1004410480452206634) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 7231889365801174908940) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3506487) (lf 8707691946493453205524) (lf 1597575)) (node (lf 8191210140627507527822) (lf 963882483530252364) (lf 8117477227315245695044) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 8265123241897275113548) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 1004423676470984774) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403029131) (lf 3195235) (lf 846777889042399268) (lf 10403029131)) (node (lf 15906349197) (lf 100059182383120) (lf 1062977063193772136) (lf 15906349197)) (node (lf 7852499013) (lf 122604942032908) (lf 7852499013) (lf 7852499013)) (node (lf 8389566565) (lf 6936606350433440595976) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677893637) (lf 13086605328) (lf 8707755006783841157158) (lf 1677893637)) (node (lf 16711622839) (lf 8265060162915189489688) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 105015708942372) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558077) (lf 8707745983091911983112) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959644171) (lf 1134996726765027356) (lf 7748479288848530505784) (lf 3959644171)) (node (lf 13758931077) (lf 1008908577555300398) (lf 13758931077) (lf 13758931077)) (node (lf 1876131) (lf 1004411580500721714) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 7453331359479384997900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8560172037099036901396) (lf 4630683653)) (node (lf 1335331) (lf 113260637323342) (lf 8707908145663846449220) (lf 1335331)) (node (lf 121509793849485) (lf 1117015860944175200) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722662989) (lf 1062960569982378058) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 891820483057057828) (lf 9887797105876965343236)) (node (lf 92487031319406406267060242) (lf 1116994970222805008) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804250415303) (lf 909804096918732812) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 972858892499451912) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 7516741648) (lf 7305793452179133595690) (lf 5838659603)) (node (lf 11585104749883086422042) (lf 918820090991198236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 68725718491165) (lf 122610311200804) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548160517701820) (lf 1062968268442927112) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537050976269) (lf 117660831105070) (lf 8707773031077955321912) (lf 33537050976269)) (node (lf 118211393151111) (lf 1117010363385823278) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 122610043519032) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 972886380558991372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 945837293393559572) (lf 9597689991)) (node (lf 56628003266567) (lf 123156241973344) (lf 1062958371496099910) (lf 56628003266567)) (node (lf 12322920488879339913230) (lf 1004393985495842824) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 115461539659858) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 3375485) (lf 990902974870536228) (lf 3154239499)) (node (lf 12617924756) (lf 6862891440528599253016) (lf 12617924756) (lf 12617924756)) (node (lf 16711950553) (lf 860280997248581652) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 8560036922513145774088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143619751945) (lf 918817891968114712) (lf 990885384295252010) (lf 18143619751945)) (node (lf 1548475) (lf 7600977378459460927516) (lf 1548475) (lf 1548475)) (node (lf 794719) (lf 909832139229970470) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 8707529812508821061644) (lf 2056415) (lf 2056415))) (node (node (lf 121508719763613) (lf 837769597188259894) (lf 8560172059089269456956) (lf 121508719763613)) (node (lf 1777801) (lf 918834387058524214) (lf 1777801) (lf 1777801)) (node (lf 6912794663) (lf 909834889686761540) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 8707854071681992327180) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 747678909788897300) (lf 548871)) (node (lf 1319055) (lf 981891933633462330) (lf 990895279899902012) (lf 1319055)) (node (lf 129207314768011) (lf 8265123232001670463546) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908967) (lf 122608700784708) (lf 1908967) (lf 1908967))) (node (node (lf 10268778629) (lf 3473755) (lf 909820588183601188) (lf 10268778629)) (node (lf 12550758539) (lf 981868287690473488) (lf 8707908153360427843666) (lf 12550758539)) (node (lf 133605092909203) (lf 1044909887320743944) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 1062977068226936936) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 117660831105059) (lf 972878685722312742) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8264961083723387158552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1044940126843371540) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 7231970428395444469768) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 918820090991370268) (lf 8117513246216660074546) (lf 6789122479188201341064)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 9445746397716005191840) (lf 1004413778987139114) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 8117369110137863028748) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3506491) (lf 7453331363877431509012) (lf 1335443)) (node (lf 270365) (lf 112161125695564) (lf 972892981386952772) (lf 270365)) (node (lf 59929625468941) (lf 9150593979034708475980) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 1062958370959122502) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3178857) (lf 945857082320945188) (lf 13624270987)) (node (lf 1360112928808026126) (lf 119852807602192) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1531287651155066948) (lf 765688908842614796) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 8121147495) (lf 972854494452875272) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 107214866432016) (lf 1044953871946678310) (lf 10537312403)) (node (lf 16711622809) (lf 9150512885654113337368) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 122608700391460) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 8117459179931387346952) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 100060054863918) (lf 7305793459875714990136) (lf 12550643867)) (node (lf 56630687948871) (lf 963882476215304238) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 990896933328093234) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 8560136003903971360780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 972886381095862292) (lf 13221568645)) (node (lf 417827) (lf 1135020368882270286) (lf 8707773038774536716358) (lf 417827)) (node (lf 13758931085) (lf 12818571300) (lf 13758931085) (lf 13758931085)) (node (lf 13429788193594314408012) (lf 122609103437898) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10537246859) (lf 3539313) (lf 990899676335603748) (lf 10537246859)) (node (lf 12550824083) (lf 1135019264605519888) (lf 12550824083) (lf 12550824083)) (node (lf 135804116164759) (lf 118756651819020) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 828737101985251336) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 138549404860432) (lf 8560172049193664806954) (lf 10268893319)) (node (lf 138001260109995) (lf 85769423536156) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733389981) (lf 129757338239012) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007735) (lf 990866692597579784) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 123156241842222) (lf 1044953873154637880) (lf 85835946946058649289785356)) (node (lf 14564253893) (lf 1117012562409111598) (lf 14564253893) (lf 14564253893)) (node (lf 6778560549) (lf 1062950674377728056) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 8117477196528920117260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 118757188861972) (lf 11208351879)) (node (lf 15503646887) (lf 1135030262339436640) (lf 1044953874362597450) (lf 15503646887)) (node (lf 16040714439) (lf 882810539452432392) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 120960775348316) (lf 7449731119) (lf 7449731119))) (node (node (lf 113259295359110) (lf 3506557) (lf 118761349333028) (lf 113259295359110)) (node (lf 31339772698647) (lf 8264843990133075312664) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570648) (lf 1004403881905946644) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531562716496056) (lf 972870987127537672) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10330320810210796666888) (lf 963877532842246168) (lf 8560136024794692288562) (lf 10330320810210796666888)) (node (lf 16980091067) (lf 918820093407363100) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 118760074952742) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 909804095509135372) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 927848737836482614) (lf 8117459208518689669180) (lf 121508719730829)) (node (lf 1663051) (lf 963870383332311094) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 945863680263340100) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1062926485658894348) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 7748434233061047418900) (lf 1106053)) (node (lf 1269903) (lf 107214866874426) (lf 7748524331441874059332) (lf 1269903)) (node (lf 8634058123378647646346) (lf 1116994970223247418) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040041) (lf 945864786217418822) (lf 2040041) (lf 2040041))) (node (node (lf 1138699) (lf 3375457) (lf 93466273333284) (lf 1138699)) (node (lf 1548459) (lf 1134990677302771728) (lf 1062970472834891868) (lf 1548459)) (node (lf 1089990970752647314) (lf 105012488208392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 127558315049064) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 136352529055779) (lf 7748515307749944885286) (lf 12013756563)) (node (lf 8120639543) (lf 7600896311467144855576) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 1062972117538930708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 8707709954294892953608) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822190145161576584) (lf 963877533110681628) (lf 1062968271261499442) (lf 7969822190145161576584)) (node (lf 1630403) (lf 963870381587218478) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7453313345080875483148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3309885) (lf 8560136008302017871892) (lf 872488965)) (node (lf 6509830169) (lf 1117004870861127756) (lf 945863681672626244) (lf 6509830169)) (node (lf 13758980293) (lf 9298276018015710412876) (lf 13758980293) (lf 13758980293)) (node (lf 16846250187) (lf 122608835002438) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 1062950674377408548) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 138546786975760) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761367) (lf 1004403881369075724) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 630578722407284744) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312389) (lf 113262784528400) (lf 990883185271996454) (lf 10537312389)) (node (lf 33539064422427) (lf 1008889886931681304) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402717) (lf 122609103093796) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 909801899304763400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 102259078152238) (lf 8117450199120411656248) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 1135019264605519918) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 105015306780722) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 972888580119150612) (lf 882786900221427845)) (node (lf 160531180961796) (lf 117660831318102) (lf 945864781184254022) (lf 160531180961796)) (node (lf 130306960629957) (lf 860264503768612872) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 990907379560972370) (lf 15906726093) (lf 15906726093))) (node (node (lf 13758472325) (lf 3375481) (lf 909835981346619428) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 1008926169741606928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 1062954524816015372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 945830694041714696) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 89620398587928) (lf 8117459198623085019178) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 8264961085922410414108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 860280998456541222) (lf 139103322218653) (lf 139103322218653)) (node (lf 14093889000144529899614) (lf 666609713080860684) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85837127663780156267462668) (lf 13087146030) (lf 990893080876646456) (lf 85837127663780156267462668)) (node (lf 15638143175) (lf 1135030259721961518) (lf 15638143175) (lf 15638143175)) (node (lf 129757943210180) (lf 882810542942093372) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490073) (lf 972892977628856332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1044916485195890708) (lf 13356032135)) (node (lf 1368201) (lf 136352529055856) (lf 8707854105766852788298) (lf 1368201)) (node (lf 1695949) (lf 1004411577682149384) (lf 1695949) (lf 1695949)) (node (lf 62129856946281) (lf 127558315868264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 120960775323684) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 819738698689396760) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694859) (lf 891817739512496148) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 7453286321284087955464) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345582600) (lf 89620399128600) (lf 8117450195821876772914) (lf 10330428900450345582600)) (node (lf 16980091037) (lf 927827292662120476) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1062954526560845862) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 1044912086343516172) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 1008913531129298998) (lf 8707773033276978577468) (lf 8117414155484147122316)) (node (lf 58829979639883) (lf 9150593966940080570422) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 122610043617348) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 846758097832935444) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 7453313349478921994260) (lf 1597573)) (node (lf 1564823) (lf 1135009369000796218) (lf 8707755023276515573828) (lf 1564823)) (node (lf 59928551710789) (lf 9150512914241415659596) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 118760544133190) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3490145) (lf 909824986230177828) (lf 2885902347)) (node (lf 15906201741) (lf 1008892084880637968) (lf 129756868542572) (lf 15906201741)) (node (lf 6241804309) (lf 666609717040283660) (lf 6241804309) (lf 6241804309)) (node (lf 8121131123) (lf 5460866824533992112136) (lf 8121131123) (lf 8121131123))) (node (node (lf 15944596496403) (lf 83567380201488) (lf 8707745999584586399782) (lf 15944596496403)) (node (lf 1515703) (lf 9297996766251510611992) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 122606686879780) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 89620667564060) (lf 1044932977870307378) (lf 3959660571)) (node (lf 6778626117) (lf 1116992771199516718) (lf 6778626117) (lf 6778626117)) (node (lf 1892581) (lf 122606955954218) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 8560117989505461846028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 7453367392674450538516) (lf 1409392645)) (node (lf 10805813401) (lf 963883583041880142) (lf 118760410087492) (lf 10805813401)) (node (lf 121509793849541) (lf 1117010363386036310) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 122610043666506) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 3342701) (lf 990895278289027108) (lf 15944059559941)) (node (lf 11289668611578869858322) (lf 1135007169977434128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104422856248573974) (lf 1004410478438940684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 6567707497755597504520) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910023) (lf 119859854393360) (lf 972875387455815722) (lf 1677910023)) (node (lf 67623924949019) (lf 1134990677303492632) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057693) (lf 14496292900) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 8707809033486695284744) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1286173) (lf 113254932529187) (lf 972886383511781432) (lf 1286173)) (node (lf 13893165191) (lf 1135020364117164078) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 1004413779926663224) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 8560172032700990390284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 972892978165727252) (lf 2617319431)) (node (lf 1315106069256880132) (lf 119857707090010) (lf 118760544305222) (lf 1315106069256880132)) (node (lf 1695823) (lf 666607518017028104) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 1044957723190165586) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1140973579) (lf 3539321) (lf 1044943972181000228) (lf 1140973579)) (node (lf 12685090965) (lf 136347495825424) (lf 12685090965) (lf 12685090965)) (node (lf 123709622509721) (lf 105013292859412) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466164280) (lf 74774575611912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7896026202252887867526) (lf 837759151089598488) (lf 990910676686569514) (lf 7896026202252887867526)) (node (lf 8389107771) (lf 7527109337371195686940) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520860) (lf 882796792805621798) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 7453151215494289850380) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 138546786975779) (lf 7453367414664683094076) (lf 121506572230797)) (node (lf 1613961) (lf 7527109351664846848054) (lf 1613961) (lf 1613961)) (node (lf 7047274567) (lf 118760075132988) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 1044953870201847820) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 882796790993436708) (lf 13745036271621)) (node (lf 1908921) (lf 1135043458626453624) (lf 1062960570519355466) (lf 1908921)) (node (lf 15034073292) (lf 945830694914506760) (lf 15034073292) (lf 15034073292)) (node (lf 1657395039200723052) (lf 14497079412) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422724115) (lf 3539327) (lf 1044956066809085988) (lf 3422724115)) (node (lf 101717107957911) (lf 981868287690653720) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 909808494965243924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332443) (lf 801715508247674888) (lf 8255332443) (lf 8255332443))) (node (node (lf 119307280507017) (lf 1134996726496591896) (lf 7453376416366379712562) (lf 119307280507017)) (node (lf 8657543225) (lf 9298122869240100470812) (lf 8657543225) (lf 8657543225)) (node (lf 1585337444088922144) (lf 122606687518758) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056893) (lf 7305658327697637818380) (lf 1056893) (lf 1056893))) (node (node (lf 270351) (lf 1116999922186387510) (lf 8560235109484052758588) (lf 270351)) (node (lf 99740291179273090748661770) (lf 7600977394952135344186) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 1044942878508122180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 118757188206612) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc2dd88510f4a1fd495b90b0a5f301b478380ab1f3600dc05a9143049a00a48e985bb0baa42c48e88621256e1fb43f887970f3e229445c9325239a4be48e483930d1216742ef83cd237d4be62d285a325f14c96394842f0ca14c7e1ef91b4a62f10ac20e931e80db4c948e8806d054a3e6a036d317264a47442ea91b500da00a48e984210856470c993d1cd25ff16942d184a125fd4c5e99291d10b76474c03685d5236a4ab442887a50fea42c499392b6a55b0e341d180431f36029c95652f58e5619423fcc8b711c22292036d1d30b76169c2d285a100da42c412492f5236a175402791d100664cec8118045267a09dc88785e10ff21fb43cb88a50956473498b83910c3e167298bd1c3087e4c5a99ec6890d16472408d916aa62f4c5c20b533b80da169c2d291d321624bd48da804f006603f412485bb0b42043c8b5868b04b21fb43cb8817058a0ccc99d829522854cee858824923a601b42d385a525ea46d40278033021e45ac34585bb0baa474412c87ed0f2e04448e488a5072618842ce85e104ee443a12cc24904b14ce6124804104bd4cde2258562a66b187c326532fa65e474a999c4a123914bd68e99333009a4bd2999c06d23a6169c2d28033266312b4811932f894204448e4532d8c421932995c72b0c9d4ca611f8192a64f17548588049236901b603690b1009246d42ea932523a14c461d18651100b213c12dc8d5117101b603690b100d6443c12585bb04b51fe6125931080db008c02c806d237e4ca48da85d523a21fb43cb88a5100a1fe4035910f0496177c1c7801723a616ec2d385a50b4616846e2826b05d64c9c8a186210b3a1a2c8b582d706660a3404d80a31f36470c22180db082e4afc1b9871b06ad4ca63f6879710aa177c1c791d30b4a168c1db84b7094212548e4532780da46fc2ef87ed0f2e01643fa87a510a221541c785bb264a47442ea829f0cb646d47cd83b50746117c210865323854c962fe863f07be175a98ac04926294c8e42887a526431fd495b531fa38602ac7cd531d83d64c6e02880daa633117c23491bf0bbe01841da5317895612948e6850723914c562dd92b6a62742c402091d3049216ec12f842d071a16942d187ed0f2e217c25684a70942408c8e691c90222125c27885072386027430f8400a62316ec12f90b0a60f1b340ae830ca5ff472497cc507092d4bd62569022a5e7217c470884aa5db217c47087eca5d7010c12685cf04b54ab61c684ad204600a400c8dc51b8e0e8c2538043007a47347cd8f0703d6029409c90e9830205e411350958b6a168c842c459075541ee2e6825e9fe71b340ae84d48f9b1fcc46087cc9a971f5c45088dc903b1c3c28c465387322072327c6530b26193a42bc61f0846194240ec63b016a105240cc5970c05201e086810b044d001e00392f5100e00ec1ed92fc900f4bd401e803b25f1200e18b86048e934bfc3fc400781c6039406e803b00724bd43a48803000e0a647f940078e92200c01d844f103a0e541ed83cd053200d486d90e9000e215c40c879b100e4bcc6918d2121bd207601a80db01520f6c1e690db21d2215c3cd880725e6424a40cd07b21024bcc98390e8900700f401d909525e6201c3cd885721d2431c1e890cc8e9300ec01c88030e920f74800474990060e5401a844f0e920eac1ca803b006a174c40c8d4b1a92421440e90df83b60784067822702164ab23a4c03b000e0f7486f47478e8e1d643a44803807600f486892eb10054ab612880db0066076c95652eb807a00ec00392eaa55b0784956480384f241fa004c00900064bb23d4c7a91005001e00480070002179c13483b5261f200442dc89510b54c363ab868111e64c2e47a88c2a613238442f5307a5de201a982c39507554c0e3cb8854a603215497fc8e1115d4bf615290fa9fe73fcc97988070f36215c87483cd1ff5423e310861f211d4bee4708804a5f30a9486952f78e5e1942430d2ef10c14bd601b803b007a3dac1ed8f72a5e7001c001862105154bc6310861f229143a600480011eef177c1da48b188ae0eaa432c79b116120767bb803b006a002400380030ba617548828621089e0a2c06d880b01561e94874886507fe100c21184f121fe15742c090f88f431e8440e52ef8f36215a976c61f07fd425614c908c90330a6484a47fb8ff6238c40c52eb87a6431a974c395089e0eaa86fc3cd21bd3dde01e803b006e3dac1ee8f76a5cf1944972c85f11c222da971c77b0d014b8647187faa5bf1e9443252dd91c21fe240dc81b25b7235440452d98bc2181296bc0fb25ab2274969c8cb0f8d4b460ab815b00654b3e0ac815500654b360a7814d00654b2e38781b10a311eb607180f88f5719a43c3856901c608ec2be8897113a1eb43d588890f8e232428180f7084e19fa964c0ad05294b1e23b83caa58b083410a81f4a5874b0c8db842123894b0e212842b23614b0611f8151032d4afe0d681b1082d471e95f91c7085a46c295fc427084246ea95ec42d23bd4aee3b0875f03ba078c11352b9841e085c0fa4fad9f5a3ec4215920c9f5b10b42148faca56f092412d52b58ec21d641478356a567120c51352b18ec21d640d78354a55f01bc956c073044d3a7e9568e9f006e00ec7ab4e9fa55a3ae40208e9ea55b00e401f80451d414aae9558fe108564a5a955c42d08523f72954c23d0709) (ReplayFast.packedGroup 6 0x12661cd849889270e6c24944d98ae6136226bc57309ad13562b984d486130df4184430d86fa0c3216bc25505ad0a56129829487970e5c1e544158732105220bc399082d125e1cd849689a315cc26844d38ae6134a2c7c56f0b1d14762b8851c8a3315c428c45178ae2145a28dc5710a354afe1cc92bea79f0e5c9e7538787364e1a7f9c5731fe54c1e1be9306a7b705c444d87d391b61f4a9ecd0a9095a42e288bd11722654f5e29b93b4910b2284442482391b6208a807c06f044d402e805900e8bdf17dc2f786ea9163175445853d5848613a40cb53d3837220729e8c06b00ee0fb29e7c0770bf20f2a9e6c2550e221c2c16b53cb8ace1e2c2bd52b5836e4ad29e4c78b0a7204949d39341277d4f1e1ae93c0a78b4f1425284a120854f1682f84ad245d4f0e38785510e8512561cd8494a22f4464256900ca0174f0c80584ad222d4f0e25284a120114f0629c93b4a77f08bc1ae93bd833e074a9ddc4ad094a48ca9dcc7830ad64ecc2418889111623d4475889710fe15ec0fe84bca76f1e0c29c93a70fc308c445181d310921f829dac23d27314ece0d48707090614029d8c71106a54ebe98981d08aff159c2bf53ada01a444c0e38f80a7570df40a88308a753226c46cc8db11b14e9e2b382310a7215ea7eac41f085a3f529d2d073248a128c94644958d3612529d1c1ad019e07c2900c5730d920f0426b500fa01e44ac2519120a07740ec90084a323d54e8612184e90325125608d8494a73f4e7c5c3853516e14e7e29c8543185d4e761f6846907954e6e7d48f5b09463e929ccc5670f1615ec44f8386a72f0e6431d85b8a72b15bc27482430f1e163a842c05321090d561bd8354a727082c10a818ea72313a4121858e901b20ec40643ab887e0eaa9c7c2130442063a9c6c111092d4e2e877849b21994e262b9856f09dd4e1e2b8857309214e162fb85f30ee90b0e12782c2a70708fc0c753818736044424a537f8e220d529becb7106ba30229bdc39b09294de62ef80610c0a4dde04188b30f6b22543da530b8d02203e985880ea6eb038c15a47a98bca1a3417a859d04d61ea4456435786f60d5a9b9c37b0e220d5a9b8c1af03e94dbe2e08604a6db093404d82889fcf093404d828c9fa74b1c1f64fcf9f9e3f4c7de841f1fcd3f4e7e78fd3083a3f027e9c4231f9f3f4c7e784291f6d4dae3b187590de130a66148c350a4a30b29b4c15309a94d9e212842124854d96105821503214d8e12680a30519214644a88509e77082c10a81968f9f22543e748099e763d3c2508f228f8f10a42158eb48d6f08ec3c385670cd2038c1998897113a23d446587e3101e23cc3e388c926c20ad407b80f90cfe1a0414285e100be026c01b86210b7a0a344058809112a23543d188a90ffa00542ce826b028a1adc104875703361bd41ab53618cd2038c159535f8ef61bec324852f0e6e19fc47488eb11894d763bf83848afb159c3c3857ca1bf036406790df00de00ca9adc5c526b300ec95b52f58b8a4bd29abc5c90c42093404d933905164d5697d87eca6a70e5c2ba85730795205e4708816833306642e685c92495066686985c521a906560ca820d03314d4608d8498a69f1bcc426534d807a0e8a9a5c0ab08254d260d881ad08254d1e41e934591ea203a9a1c5670afa07449a0c8990fb723ac3ed533f82a6065a99ed30b10d94cde386870b0b714cc63198674a62b02ac20a5313840603da97fc70f0aa21d1297cc6690d014ab6055841691c7154445cc3790e8d227e422885f9142227a42ac23d07111fe638381a9068507e62b8837b0e361dd20fbc1f7041607e23d8c59d0ff2194212ec5c304b91e962f38065076d1e7e95b879b81021e5e3f786f391c61ec2036c6f300da473c2e991b50ba247443cd806d239e474c3cf91a90fda1e5c42f85d3236a17448e893131f360e342d285a32662128497c91c92386125c30f84f10802028c14e91428f3f1fc43cf88b900da473c2e991b523a617448e885bb0e561e9432892f90c3e470a3d2c06d239e474c2e991b50ba2474420f92f923851e6e20f91c300da473c2e992ff23691bce03691cf0ba646d498a90b080db01b478390b1255a21548e185bb0de617548e8861f256e1fc43cf88b90f4a194442b8427239a3e6c150879b03d60ba23cdc06d1e0e4ab442a91c30de617548e885bb21624adc3f8879f1172187c3d28651084e3e6c150805308361fbc3cd87b101b600a41e682e9237e04e4030932f82c2020a3d2c06d1e0e42c495685bb0de617548e892b70fe21e7c3dd87ed0f2e217c42a91c323a61cac8d487a505423e6a3d2c729239a1c7c30f8391013a109c20080cb09e206fc99b46f380da3c1c85892ad0b764adc99e806d1e0e46d42fe85d7255a21548e1839123a616ec3fa87a510a20e8c20d8421083a12b425086f31f36473481191c900a207ac99784cd0272065c12186590ac94cf68da91d30b4a168c25684a1204647249978494a63309243f6825c8de701b42fe83ec8ddf1bcc3ad86eea55b00ec8584855a55a16942d08855071a0e3c8da91bf086e11a420a4855a55a01b478385bb0b4a168497f91b5216210dc20a92b70fda1e5c42a9318a6774adc993c64f262f096c3f852ffa3a64be625684a70942408c8e691c902224bfa956d1d30b7600a497c91b526764ab498b9326a67701b478380ab1f36)) (q (ReplayFast.packedGroup 6 0x1a62b3814300d215faa65c05f04d551561189454a9931bec39b482f905e074aa63c7630d8e1b349c08518a98b055418454c388ca21bc44e54c181b20db49b854bf919a19faa5ec15d09ad52ee0a984d6a9734f8c9ced39d0e6952de07280e3177952d61cd83990a2d52ce0d781f2a9631aec17c54af8fca21caa56c07b01f120be3ef882ea95719a41309374a9531f4c3f154a780be178498854a583421402a51c865114d4b7e23384650bbe4b7c20054a1818e1efc429549f851a017c405c7a310155276302949b90ca2132a4cc71905220d5aa34c37b28d1525e0268067006552569ce93e2a9271f4c4208388a92305440c9548f8362152c0fa53e9a7d21192a46c88b1131522e1c381d529131f7c422548781ca03daa42c64921bd520e43e88970afd512e0cf944aa90306ac0d68032a8970d84a2547e7a5a61f9aa3fc8c30cfd51f632e8746a8f706bc9b947ab83521c1c3d554798eb61d8c3a254778f7e22faa3ac295055151ce3c787110e8951c63bf835f284551be3628774a8db0fc4a35c66f08c951a638a835528cf1a543ba54658cde0acaa31c60528c321943f752dfa5be1fa2a2fc6390529517638c8356a8b71c3c2a48744a8b31e5498c50df81c619a486f541986c650629f4d3e901ed1ae61b086b8a8af038c07b54558a7e514e3be93e2a8a30d8ca16544f850a4d82a26c22d0a724e62a25c6fd068951263bf9447870e1cdca22c8d1107d04ae098812b0065510e43888aca883137c99f4405836210129fad3f50cfd502e11d940aa84319a4a10543f908a217c2bf54218f125082a1ec203284550ee3fb8852a8734b542bf5437a68a1f02a1ac21d031d50ce38383f10a0550c6967830ea85f03a4233542d845e14fc9cc542b8e361472a14c12502e123fe35d814b097d1ae637e819f0a7e1df41188567112e226441587db11a20d141a181d303aa1cdc39a88ff0136188434580ff0186193445b92fb102e229414582c30d7219b4454542782a20c329ffc66727fd50960719423870e501407b5421a812507e9fb867ea83b06a4281541b82a20c3a989d31303a950663bf8386a82f06c428d54158cce1192a09c83b11dd1016202851aa8231724a07d3dd281b4c5c328540b8a6e4e62341c12503a519f6341874d0cf9502611794078f120e1aa02c7c91089500e3c58386a803217c40a53ff81ca11929fed2d301f14fee4648680a7f34d049f153f7908e233a9fad3eb0afd4fce3eb8844a7e3068437d93ef890614029f6d3e327d7217c46653e990da1f029f3c66f05694ee637d8500a76708740cb539d91a222629b3d2d501f14d361d1934390a21fa2992c14302e101a63d3889680cf019c0348226a6231e8c3f452d7a5ae4f7a963c2091159437e07b867f0f96233a83dc3bb09ad3dde07280f891ff1cd42e287368d6f0dec35b48fd80a2437a47dc5cb263123e61cc939c91ef0e3498847ab8a461eaa47ac6b127711ea612587a891d708c49a1479f80761e7a2bdc7830af523a62e2932491c315a49d948db884e4d9a1d5c399075523561c6934c91970e3c7bb48a1808a41ea44ac5cd256d0976124825c857f093c15f42578492095a146c24d05190a2e126828a88070e44201489184721eb21d8c38f07610ede1c783b684d7092c1354269849609a21ffc39107fd0a261268288858f093c16342c5849e0b12160c24f058121261cb92c687470e341d143b3871e0eca1dac38f07690ee61c783b889ff15a427f45038ad2140a232c56d08c913f62b484fc8fcb21243f248479092211a3e5c8490f95082645082088fbf22843ef4871914221c241dc8a111211f2645087c88faf22843eb40159076005241cc83b10711fde41d87f68f7f20ec3df47b790761eda40fc83b103d1e8e44a87a28f7b22543de48c991962322437c8cb10dd204e465881290f3236c43c488191b62202468c8eb11d1222e475888a90ef23ac43b486b91d621aa416c8eb105922a647a88a88f4f23d43d3488991ea222243ec8f510f921b647a886c905723d4415482191ea2082460c8c111a120d6460883490532304414470991aa1c22431c8d510c520ce46a88328f7723543dd48a591c222923cac8e10f291d5e47d875691e723fc3ab48e591ee1d5a456c8fd0ead22ae47c8756915323cc3ab470991ca1c222cec8a90b39229e453859c914b22942ce47eb915a16723f4c8ab0b3908263f482088fcf1f9c10447e58fd608223f1c7e504111e9e3f18208802b1e9c00a47a38f4600523cec79d00291e663cc80148f2b1e5400a425f8492171412f53e580aa4c12282c5690a0914062b48500897315ac25c44bd8ad612f225dc56b097512fe2b584be88cf15b423343fd87220ff2200c39108010fee1c883faa7c7159c2bd45798ace15e2458c39511614f4e2b893d2a7c308f49e553b186f64ec240ec57110394e462b79390a10b0e5484253698ae64da29cbc253272d4dfe1bd937ea71b0e6c9c653df847615f242ac78b10a94d8e3149362a6930e649a4534b87324d2a9a8c69b26a14ab61cc92aca7bb172499c531587324c523d2c38f0f4942560299094a597154496544758aea11d228ac5710a2910661cc841888270e64209441187321042185c37d06150c3e1be830e86230df41884491873612421acc37b06b10d4e1bd835286a30dec1a8427384a209ca964c2532591) (q (ReplayFast.packedGroup 6 0x4c8c1d1558380925564a988d890c424adc3f687f525f6205c3da885111aa10b46608275054236f46ec8335051a002c0088083062a0afa675c03d0bbe01841c7824f083e187c1d1884b10a6213498188a50f6e33aaac0c5070156125c20b80232aff16a4139557daa623484310803d0bbe01841c7824f10b61ed442888cb076e020c46a845f096e05842148d7b1a7a350c28385811a7213bc34886d1114a22bca9653e9807a1fd442888d5085a107c9f4557b80764c8a9f4c5df00c21fb43fa87ef26061ed443288cb01060204301823301ca19dc9f45577807655d63f6825caa630dec6cec63b016a0a5262ac37b1c1638cc62a8d511d320e340248dab1b3a558446a842d083e336c72580ab2a61558642987f704b936ae2ef8061049e188495b87ed0fea1fbc98188a50f6a33ae43288cb076e1a44347868d0106180c302866729f21e0444288ac99cf32a4aac837b06fa339c2cf85bb0b42168c2e985d504e60164010802300d60a5416b957519d638cc7498db71aa23a646ce838f0bbe093c01d8621256e1fb498188a5076e1a4425b937b1ccd33ae1bd837d05ae0a546758da51a4a36c46c08db3071e177c124803b0c424adc3f69303114a0edc3448daa99d733acab083db1ce555861c7868b049e0dec14a85df2ac24c0c45295771196366422f861f082a3632ab0c7ed2ac255e601d825caaef177c1c79303114a232c314862108be10547225575992e324463a8c8d18c631a46358621071e177c124868b114a1fb412c54a3a9461812ab9d4610c0555c631088a4aadf09e46544be996560c545f4556d865a1bc2ab5ccc119ee0724711556984e616ac16b4ce799ce32a2a31c5c328c60972ab3c797010555962b680e90411545e97787989c3b0c5c5424ceb87b63872673d55906f60df498280170032006c01a8055009e014c13985a90b561764307829507b633343b7821f09ae4dec1bd837d05ae38741c795171a1e317466f8ce719d6340c2e180610492026c0849458aa2f364c1c7809b1906545cab0c3db1a79545e030837b06fa0b5c124951726061e541db810101fe36ae25b937b1b55545e3f69516aab71e8c3fa555986fa54e62fc807704e5539e6e28e7f0dae39ca6bdc37d0822104c2d4802104e535de31792ac9ae70274a7380ca995332a4aac4d678042036a654cca91ae6129c6bd4d5d8fee4ada68ec8bf19c71fdc12c4ca98a3e556c68e8ce30836112c2288453087235746bb8ca91ace173c024953927ba02743f687f50fe24c243de825b0802032c32881a1045e0d8c6bad4191aaf52240e94ce399c6355c6ba555f8ba64f926b7c09d1ad71fd43de80ca99c7338c6b58d6f07b635742508d7a9ac711a43294ce39ade34742e1955b19c6557c9f28d5d00924adc3fa88510fda4c0caa381110b020e8cab08d670a0e4e3424985af096e13042088d6308be558e2ef83b0aac3556c671841f084235dc654805103d604e42b2818b0e7a0b8aaafd55b19c634742e185a32702557c6ae8d1d00924adc3fa88512ab6338c2d1938d0a0e359c9c0811107461084654805103d604e42718d6eaabf087c3b783db079a135aaaec5072559556e6bd84ad2ab335741ed8d6eaaaf16042775555803600a406d5553883655462c08564aa9f10b41d1554d8fae05c2aa5c7f32a932304354552988b64c126abcd7b1aae12b4a94554786f60df4aa0c11b0d360b5aa9ec62f0cbd356602993049aaf338caa08d57054232a26abcce32a8255246bb95391a3a35ec2e682dd1ab20d6c9ee953d2a8e1fc4394825b0c9a552c14b8d56aa974f743fa87bd0fda4bec02093571fce026ca9d833b0cd2031c116937503a61f7c40a554985465506aa08d5906f60df408782d70d3635ac6bd84a12a5354a46b75547aa7234749ee953d281954e631095391aad551612d864aaa67095ca9980c6aa87000c002828d10360b12a9ec42d1aba174ca9e5541857254fe13f82e2aa7b106c21693e51ab954ee04d80caaa730dec30c861f052a02d46b35537866a54d63108fe6aa671eec3f855318c760a52a97c5df00c20edaa96c5df26dd54ae2609380aa530f846ae55278c2e1baaa92c6690cfd548e37e88a8aa43208441e54238f1208e4a11551f908e23caa8ec48f09b1546e24183f10a5249aaa33c69928cd546637e8736aa2f011412b55158bfa52b41f6546b81d251aaa61c23b01ca530c2bf551380761734a88c0830f2e4adaa87c1bb0e361462a5cc77d297154363c886ecaa171e44a815405a80a0e22a84c19f2a0f1bf41a1550586de4dcaa81c2410b1d54063c594ff847615faa7ec6bb02960beaa7dc53f03a953e60a186b1097953de15c82e6a9eb4b3c01982cb061953ce1678354a9e3199c33f47dd91921f720e5c1cb039a3d82a77c6b129d6237442f88850afe07f425e54ed82ba1362292c52515e953ae35886dca4ef3f3c46d9227085a49da08cc119022a089aa74d2711fc2108491e52aba55648e25f1c14102862f8aa73c533080153960d7836903e1538e1bd81af044d53860d78356a963052ca5854df868a0e1ca6ec82d107d5276a4e83a2a8f70dc4a3d5403847a500aa6dc707283953660d7937ea9af155ca6ac24126e1534e11c93610f124d14a68c83d071151fe454947ea62708b43e487df2625533e96a80f6a99b052c35d8209104e0be23f3c7e701ed) (ReplayFast.packedGroup 6 0x113447d4e99aade36f4747884d191a00ec95b956f04f61fd44288e83089a37fa741c84d007609ec20d83a29b7b55bc66a884d191a00ec13d841b0b9236f474c8e43013a56743f687f50fe24c243de885104b6100406586510a663a0c22583a31bfd567642694e78b924d6274cd56f1b7a213466a85c9191a00ec13d841b2a62365c95b809b0fda1fd43f892fb0f7a096c14580c70c9a1944334877b26164dd26dec6210c3e365ca988e42909b32a413b8dbd109a318c01b8ca29d270cd4aa14dbdab3e213413d8dbd1d2537266e4803d006e32ea6e4cc6f0086315a426cdc9109a09ec749c44f1a55396e6569531198938ce2ef86029b9337246518d4d04f62134695956f1a9232a4aac8d311c663484310843704321da4225851b013609342de85df04ee09d46318d2700c2396c3d788af1a1e0c6c3024e5b871e4c0c4528795076e1a1424580fd096e126469c4e33aade35242de884d1a5609ec20d95311a6a02742258d43052e34a40e6872f019651dc42b4e1798de01846f04dc9909a09ec2268d2a90c321841ff484daade35242e0827b083632a4aac82770746213443288530f6e212c9818d3118c601842ef952d1a1e0edc3688161096e34f423e84ee84f732a413c827a9b7b012401e8c6299ef16bc14a4ceb83d6036a673c09b013a360ca988de698db216c3f44c4f9d32129c742427b99ce09ec47dc8fb0b86170469548fb9bfe173c6a4427b99ce32a447d827b1bfe31b46274c7590461f8a636c2751951313e74984a11cb6551c459c2a305c509ee3b0876f04f6220e19686ea87eb16a432f427b9952339c45983f5189e012495b87ed0fea1fbc98187b510ca09ec25684a7094209d4636486f90de220a636c0492ab20df463685d90bbe09cc67b8e231c2e005c02c80232a26551c0b082e303da04e2636d36f0dae539c6de8dc900c2343c1db8161096e555a13dc8fb11660df413d955918ea33ac13a8c6c989f32a46738c4f1c664ada627c7ef10ca32a4aac8ce71bc2177c627860484f701ac13d82730b3e16a42d5865f06ea338e174959505c5313e6278ca887eb32a467388b307ea22d667188b487eb0fd4ace559f84ee32a2acecce71c15562e08487949c6700ecac943f5995255647198ca919ce22cc02492b70fea21441d187ed26060e3412485df19d6180cac5811d09465674189827b07ea018464b43f58f020ed41db86670d6253ac46e888510e212f4103814708ca0fd43d1559d8f0232a467388fb0c7e087c108837d2b3a09cc02c806b076a0edc0c786670d6219fc46388c311024d1425e94f9040e052c15a8af6ab3b167c2d4865f2b370dd4174558b9952339c4598ceb0bbe012495b87f50f6a1fb4981958b04ee325aacac37b06fa563608782d6ab171e040308d0f01020edc119831b2b07050ca75957d9a9605c26e6d525101e4dd2459cd2b1a9222cc6a895591a6236c413a8d269b631b5ca9648b39166350c2538d509167352445988511b62337c4578d512ab234c42ef9303071a128469c8d3d2a8e0444692824f0d1622946e683a311aa00d40218c63194655ee0c48e2d83d604e26e6d5591a620df46e682730b564e049c684b70a0e0ec41f98d349b9b186402c8021076a117c1f984151a6936c62568d509af7117c23f4ceb809233ac95b4d0f80c2020a636cc970dae31b262ac04502d2544247dcc552ab223ec6f08dff1a56177c13b8c6f00764adc3f788650c0a313e36b82751b7123ee62a95591b621a2c68788fb1a6238b462795832af238443fa841f10a22352627d5591c5a562cac695910c4254c46c448fb9a1e23ec6a68049189e324413d8dcd256e1b5c675c7ef10ca54b2627c0490bbe1a2c127838d00c255dcabd9303114a0e8c1da84a70942117c1f98e851cc239142838d7a91f7343c34588fb04ee318c62785df049e0e346758d352a623484310957d0fd136c662a95951b62551c2508e5aab2b5564aca8da52a8e128470b5595ab2a551cacd84a11cc1566eaa388fb2b33128469c48fb809209242ef838d256e23ec3fa87ef10a221941d1952d0c061a7cac0c64311493156aac8c551d2656040358e0b1c66325c6a88e99007a38a2ac0d5952b02382aacbc06102d2020aac0c37b06fa09cc2d582d7021e551caac95972b02385c2518cf6ab2f39842518d12ab030dec1be82730b560b5c08780290bb216a4aa395811a72128c66f5581871a0924024825d0fda1fd43f793e926062144432958b0746180cac88643082a5604452845f090a0ec2acad5591b4236946928db3009209749f4958784ee31aa714d3e9256d315662a8dff1a1f3524747804904ee32346878cd5085a38a2687c0491a1e390c20f8e29a64623526e5c0a90529343eaac8e2900c201241be8d0f256e005c3f682732606561a687c0ab2ab238a4030804904ea4adc6e587f50f6a214404188d502d210a406d8d0f03d63a0aac3c5a90bb24c5422f83b498d3026c0634c5598aa561c634959384ee31ba634cc6904ee3242634d58b2b2254c4ac9862118d1564eac595912b1a1a143489580ab2309dc63c558180920df413b8c7d256e1fd442883a3085210b4644958118ad5636024838d2b1a093cac7cd5d0fd55636aac837d0bb2177c139806b18e9562e20f958580925612ac4c7f510a20e8a634c27718d1561e62a827718c53156aac8c54ab0b)))) (q (q (ReplayFast.packedGroup 6 0xb0c6bbc8170fd935ce1508cba993b328c1508c9c9abb107c66b4d43a8321e9c41e4d39845e522a693c7f71a27173c02492b6993b344c64e4d19883e187c3284d13895a336a651c45b05cd324600882c491bf211c46f4c7d9922116c6958ca318fa349c6898cdf1aa2014425084a71a7234f46a18111031638b2689c11d05cd340e19a836499fb111caae481f858a207c3f54cc986ca1e9441bc85b106d33063c286dd195b237c423838899531e141c44c918542328a63ecca30626315e15082e297bf0dec1be88d396aa0d745ef44f5847251c222dc45b1aa2116c69595472b31122e96e826888b7116c2e785cd1c15116e27a88d308b6551c24548d389ea33c4aa38ded094a382a27ad5472b2a043c2d782dd09ea32ec6f68c7d1b0609643f8825b1bae014470587690ec20a9470287410c424bd424e841b1bf237cc0f5813909d21592426c35f0d5113d602484f51aba234a27ad54709ea043caa38c571099323618b831b15ed31f61bd8dca98af014462b8e67093639fcabd8e8898af014425084a71ca255ec72b484d85ba5654342810f2a8e315c42684a10d52377439582a51cc12136035884d00be012495b87f50f6a0144733849b1d1207ac997813898af0124aa3806b256e1fd43da8c57109a017c18d808298f301ac130828298d7017c0414c5785b6551c6e984a11b81213663e84a1192d13d666484a119b5122e68184a11a31116e25695470946399a224c4491aed09ee16d8e0b01431294678406b909a116c2e1806b0076315c13d825d0fea214474180a1197509ee62b806b09ea213422d85c304f632a4aac8c6b18f254c421d848b1b4a36cc6d08d8127d24baa245c27b18d631e421d953118ae2134035803b00f6116c2e1824919525564aa3825d0fda1fd498188511d06378470b8ce71c0a37b46c1838f0bbe0edc3d18621091531e662b884d00d600ec22d85c304f6106c6f3956111a931ae62b884d00d600ec27a845b0b8632a4aac809d18d631e46d28db31c52368263cc39118ae2134035803b00f6116c2e1824919525564aa3825d0fda1fd498188511d06378470b8e051bda177c1db87950c3e122e24588a498d702741c88c57109a01ac01d807b09ea116c2e182491952556431f825d0fda1fd43f793030f6a21444328e831b4237846288e172a8e177c1db83b51a1e1e5404086030c0a37b40a3866708c608cc0838781041252fa62bc84d00d600ec27a845b0b8609ec20d844d089e10dc2258c571b6632c46d48daf0c3e027495b87ed0fea1fc498487bd04b6562262bc27b089610dc227844d109a01ac01d845b0492106c654955906f60df4aa3825d0fda1fd498487bd18d6565416b80fd0052008c13985a9052a315c63c8391013a1e8c06580612ad531e6426827b0836113422784370896551c035803b08b632a412e87ed26120dec1be8c6b05ae00a401182730b520a5462b95950fea1ef46c68e411ae633f2635c84d00d600ec22d8ca904ba1fc412d87ed2612551c13d844b086e113c226841b06f60df42d586850b5e09cc010829518ae31e46358d8d1c82392c644c62111d131e67308e451d0a366404e862909e531ae42687f104b61fd43de87ed261201ac01d845b0b86092413d841b195255641c8861f013a100432888a5019614cc2ef8e2298af335c6648cc519a632b430f80a309e501ae654837d1a26315c63595950b5609cc0358c8c98d721340208045009209ec678844f1939315e6548d132a8e116c426827b083609743f693092ade113c21b844b18d6324413b8c7d18ae31e4644809d09e713cc2004c918c3e5642635c27b2ade112c227844d109a116c12e87f50f7a31ac20d8cc11922335c7428d73839254ea689c4f52b0e32a2648c4f519520df46d98c911a2601acaca85ab04e531ae27a8ca906f60df42d485af04e6008c03582d718d5330627a8ca906f60df46d98d9919220a5403580292ad1221e98b864c89eb09ec27a844f110d22fe6ae88be910f221c27a8dbd109a116c2e1827b083632a4aac843708964adc6d587ed0fea1fc46608e111c464c243de825b1ae5562620080cb0a66215a6d5cca904ee221c6de884d08b6170c95b8dab18ae1fc412d87f50f7a1fb4984827b09ea112c21b8dbd109a116c2e1841b191231e46b9c8570c3e35ca6d5c84d1b7a116c2e192b70fe2096c3f693030bbe0e3c13d84f5089610dc4438061076e15ac6d595891cda38ec6c98857052e1cbc6ef558987b613d2443c88709ea0f6c73c488789ea113413d44f589ea36f4426845b0b86092465495592b1201ec95b87ed0fea1fbc98187b510a221947418c511bc232ec70b838f0bbe343c67383b70102181411981430f2a03c408281090fca221ca7c55899b7a55be426845b0b864adc6de884d08b6170c13d841b0fea21441d19593195113d66de8ca92ade564c050c45b195255646f085df18a202e442685c304f6106c03092b70fda1fd498193090f6a0edc1da8d0f010208cc0a180e508aa10f42298e051bce37e43f3861f09ea0284200556f9b7a213422d85c3256e213422d85c304f63a6620d95889b7b32a413b8c8d909a00ec020804904f631bc2278c5688b732a413b956f191a36f422d8e991bfe3a0c42987f726b2213274ccdbd089e09ea22dc84d2ade09ec47d85c908b63a3a6ded56f1b7a3a3c74c956f04f6) (q (ReplayFast.packedGroup 6 0x129cace8cf49a47353c6c588bd1a22348c6a38d9b2b3a34ba6cdd4ed093634ea691d5a11a4656446cd8d2e9b3f10e423f4d9b885a010c2de8c958746188404d842d008632526cad49b26dd364601b93789a9f353c6c5c8bd1a2236d46c58d171af23644a768e649af315cc2ba85e10bbe35e26c8c5710aea09242e18d951b221864208841b00824adc3fa8851074610dc7044d95808255d26c8c393114a1a2474e4d8f80be1e7a6c5d5bd117a362c20d80411a22170c21c84371b22363c3fa8851074637f46448e0e9b2301042e188be9b1722f4ad08db519d256846cd8d110b8609242b885751b2a569c20984111b22008430c85a907264d4c6c585df1b1e1fb445286891b3d3656ad08d9b1a2236fc6e884371b2a361c24d94ed1b21374621c856f0ae215726dfc0410b8656842b88575037e36fc0f68d95085e4adc3fa87bd10a2032c04b8413086e0e8c6c34dbf837e0104ad080b90426086c0fa8dbf0fea097c6cf4dbf8f7a10e4ad085710aea104c20880970b42032c9f2842d1b0d363e0208d8e9b6b52fc45e4d37902e0b0264ac56f0ae256aa45ece370ae238fc2b79323192a34dc2138db5013a187c68885bd1c721c7c32888bd0f7a032c0df855d1bb636fc6e84e399c6e38fc9918c951a2216f46da8d37013a187c2138ddb1b7e15bc2b8855b1ba3112c6978dd118ca0f9c6a04ddb8ade15c43fa87f10f7a39226dfcd11192a36d46c7c5bd256d34de6da8c951a6e34447278dbf1b1e376a6dfd4ed1c721a242de872b04be1fcc46086a90da21b5c6df4d8fa9da38e4727868904920e4c6888d690b7a0a5c95b8d8f2ae21fb2ad5c853109e1efc724c25b01961944718c1bf2b3137466888e371c7e4c8c64a84270c3e02746da85bd0ade15c446a88f710a61c7c3df95aa9b6b010401b80431a5e0f7c6324c959c9202741c894ed1cca34446e882db1a9e36d412480412b7204243f68c950f2935e671893cf1af1325613e8275192a017c6bc4dd19ba253b47328d110ebe15bc3b685711d3a1bac2df86890dae353cadc87f311821aa438f855f1cfa04cc9c455c58d6622a2ae1c5e10c054c8e71b8e3f2646115ca7695c4a64753b40208d110b86571c99195c2ab8f34442e182492b8e115c6f58df11c42368c1c886912b721fb445286290536361aae3c4571a22519414d95c50492170c02095b90fda1fd442895c31bd6383c6f88e211b0e0e4434486291149570eae18e390942393aae2cd2f1aaa128469d4d338bc2177c68fcd1f279e34caae1c4210745570611e878b0712227c9f04e3f9c6e340471f8cf5008634442e08421074656f42288d17013a213c12d856f0ae257040df855f0e3e3462ae0ccf5008634442e08e779cee0e8aad4c56f0426086c2b895a8a887510c2334e379c6e343468d8e719c7e129c67a4ce58ae615d42f085df19ca4f3c67d4e3f87b6342a71bce711c6e0f6ca768e81093a39526dfcdbf1c7e38560c593889ad315cc2ba85e10bbe35a49e78e149c6f39c471b94ed2b82129c73555c19ce2126c71b54afa95e119271bd4ed1c1e12746f84e218ae615d42f085df1ac24f3c6f24d718ae615d46b893cf1c4135fe2b985751afe4f3c71b4e719d1a39c4a768e5907b612846fe55bf87b639c2adec56f0aea11faaddd3eb0cfd56e62e19338ab6f0cd49b155a58ae215d4ad255b591b222aaad9c0650bce0ed2a94c0530baa54a2ac9c0531162564aad8c5730ae2124c9c380230b564d4a3f1c8810fc539de42987bf0195344673b8d10ab271d9c3af856f0ae211642ad95930ab939de1ed8e7688af115cad7c5d527c956b638f95ab8abe06fc06555a98aba1cf40f855a78ae615c42ba8413082200a42d78498ab4b10f49a555a383da1572ad0c5710aea567e05a863b083152fe21d94beab2310fcac8559d886e5642accc71f0abd564e0f78740ab2315c42ba841308220064ac4c5a1260951962b9857119853a5e186830f059a2cd613785b88a4b149474b8b330a7e2cd274bc5270a662cea72fc0e928c9380e3b3875f27ca07b42ea87409a23380c68894ed1cbe128474b5587846255beaae93e29a2355bc688557b82021a24988556f895a3a5a3d9c7bb0f6555ae3c4866704724fec1c455698f0e4f7caaed3eb0d0155663dd879ca7f74fec4215543a88a1cd2a76c5730ae2535e088849299870e6c9a84cab99864f3c65554bf8ae215d4a45c62f08211cf62b785710e7a156aa38c78f0aae540aa1ec547018608b43bd8363287a522aa23c71b03760d5a99dc77f0df6511a997c5670a6e1a8c2bd93a90db92bb61b5937e8a4b2bb42928aeea6430c9418752eba936180a973c06504d113ce04e842509e53a263de93209d071ca499d4e678e1e1452730c62f0829395e31d84169c970e4c08380990f2938b62ad81b10ac938a60d8851c9c2f1e149634e118bc2017c13443ff813a187c1ff4df9837e158a6eec5df00c20ed26e9c5e12995372e2ef86049b83160495243ff884e0ffa6dec7630eb61d026d9c6cd29d936be04e861f084e4b9c1ff483390661fc26d5c37129ad36a6020803b1d5135de14781b706a135ce08482c51aee4ada2cacda90b2a09643f692fb102e35ca6d4c2c12a861e843f982569b334b843f74d8d8a0e4e326b9c2c1057e166c008828c99471e141c288df0db932766518c9d1ae536062e6868b256e) (ReplayFast.packedGroup 6 0x8dc0a09628a92b5254a8c56358b021ba2b19c31f2c4d58c60d8854f0a3558be2a89416aab35564065557daafa1b72b16c7830afd58ae014802301dd58a69ed93caac4f0b24983562582ba0c42b11c14b09791f863f093e299d333a4040562185ae0b92b0fc77d0a6e4f8ab0ec2c905cd586e18d831517f5586629f83632b99585e18f82e8ac2b0f9ca38561389b6520ab08c2c915d9583e10a8310ac1b05049c347998de61e62b05c51b0a2a06d49bd56098f0e15fab03c14102e158163c38578ac07056c13956018bbe518aaffc80702bd57f61dd8674a95352a40b851c7a38e3e847ca841f1f2d1a1e34388a4abf7179c1dc55f9837606cc24b55f7807655e4030879aabeb0574187448b89161fb2af9c03b00823ad2aa2d5450fe14b9e2f392e6abe349ec7f58421248d57be11795ed86c64d72976c88b107d3a2621b844b0a3531a60208e8918d10766976840083af075c0fd81d882ef1d943ae874082e705dc0fe8172abd708040e950eba1a63de421090eaabd3153439f40cd819a43ac869841d2201579e2148f6aabcb237c1c255e380be571aaf0c235070a237c37055df828605045f755dd8d66050496355db883e4332aecc2370afd575e20f88d4abab200442d87a4aba7109c23255d180723b4aae7c6ff080157369f0889f25511c2636b929e8b3b1c242ce55cb8d661b82066c0cd219e108c86440cd883e10a487340c9819a000c06455c985b607c2ae3c03d01024d3e9a788d4ab7306bc1aa55b5ab6a1b827d3cfa7083e3e92ad5d5ab2192109c7b555ab885a107c7b74fb188423ec2ad2d24b24fe10847f7559d8d1603fc16252eba5d60e8aacbc61f11ed53ee07f8d6891fb094447e4c95872632526b9c6911ae553362b594cc80d308dc03448f78b8e23daa5ec6c529794ba611c92e89af314846bc4d238136348a997c779265d4fa62e393e89b9b19a46e65425846253ea991c239284917a62f493229c4f08ec7134e038ab2380a68cc5c71a3151b6074946ca86706a4a1955918472515a9ccc23b27314fc629693f08af7159c2bd55758b9e55d298cc15926314c860a893209b5301246d4551d8d8a5472a84c3612a1150661179418a91f0904a47544184865102202c54f0809228612488a0a5531e2c95452cb8ae24b2aabac04907453fc68438ff1095a41faab9c5c111a955c604d8621051552fe2838416a97b16dc2da92d100660f0c26b549b8a424f82a41c6cd29794e1e35982f8a6a7114c014801b03ca036a9a8c1b10a314c8e31585d10b7101c60388226a63309b418752e987024d1c9ba52d7a43e4884394921aa3eb0b6c16c81f292df08d40b8496d92da25bc2dc4e9d845e08e411a8a809ccb3994214841f23e939968f2842323bd393e29c90689c932f540718ada9c7f120c29690609c7318ec05a85590aa2105a71bc6710b71389e07194cf27bd3886072866708cd386e21c8ddb8166143c20b4dd18f1a1ba26dac71105920dac1aa82150611369e33395689af32384a4693ca9ae308c40e94b39862e0c5459c4d6d8f0653aa6b4c68b058535963c18237290653e26b0c87d11ad347e229847e9a0f34bc676c4ad1aa932ae42d87f498cf00e4acb44998ebe15bc2b9876d271e341a080c1010ae615d468f4101820217f445e8cab0e7a53b467285750ae612649e78d7f093a128471395931bc912662fe873d29da33946b28d7f094235c41e78d60820335a4633803b0202376c6724101820215cc2b8839b26a2124c9c38ced1afe008c2d58d8126a60bac1398d648203040407f849919ca1a6c6764d6987aa37426add573256d12662b9857101fa040424c8ce499db15cc2ba8cec98ef177c2f08d711ab638841e78d6504ea31da6adc5df0bc2356c2568d7e9ab7177c2f085fd0e7a53b467284a11afd31de2ef85e118ee35c2699c1eb0ab9345e04a819699db369c9e78d5a99cb15cc2ba8d6d279e386a63bc5e10bbe33946338d6928ca16442ec85fd1afe36d445e8cab19da345c01d8161256e34cc3fa8d790f6a54a463b8e210942386a6dac75f0eda17f43758ce50ade15cc08e938f09dd33966b494650bbe0f6470d8db519ca177c2f08ddb894a35fa6dac1891a2d35a66b48db51a2d374613b8d649b6b02549c74d6984421db418685e10bbe16442ec8ced1a2e05840c48c6700764adc3fa87b518ee3594041805904e531de9a980590105319e2b9857518ee4f3c6334d338b224adc3fa88511a660f6c7104d338b2215c42ba83a30836107c9a58d689a2f17f43af856f0ae61db4683c6eb09dd3406124881f114a001498c4cab8ae615d46554ced8ae615d46994ce98f6e2172650c03b00be544239ec8bd194236d468b8d1108aa376c67a8ce10092346c6768571089234042e1857319d20e8c20e84a11a1a341c39e839b26a20b9a674c571089234041c885c30492339442588a50c520a7c6744db5917a32846da8ce10492374468d8ced1a2233942e183910fd221446ed8cf50092107c1d14ddb917a32842b78575089e11fa6e8c61f0c423404ad08ce89b7f014c9744db5ab4a3402676c5730ae21a243458d07198633b26cdc5df0f61362e11d92d69a9f09342de95709a8f1b5c9be4c9582121a4440f48bd917a52fc64a4d23839a032a64ac8bd1a22353c6918d472b4233a42de959119ea010c2168c949a8f348c45e8d0d1a36))) (q (ReplayFast.packedGroup 6 0x5582b21c6c72c85583618c960ca85f19bca1753db8d8e4f6a9dbc715276d58be387962eabeb1b34afa551d82ae5472a6cc37129b152be2b694ae903f093c40f4fd3adb23f4ab7ad6f52c115cf62f885b8a87750ec9ee573ba4723f74210926caa670104a995739980e0d745b7573794ae120c53041bd81620d3408b81bcae6b478cac290bcae670eeca4153f382ea4fcc1c05711a522128c83b5605836e5b227fecffd2e2240127fec4a1095a3ff2addc7872b765812b98c35d180919ee33d96eeae5f285c1ae89a2a7db1e1c9f6867eae4b5c94b77572d85924ec2b95c5f30ce95ca609295ea88df17c423786748cf74fdc33d5727a80e5c969fb96dc805f00740175097866a35ca848d097211a12848484f41894e126c7a057239dbe3b4c2568eb8ae43019498847978f2e095ab8fc5cb220d420602f80612101408680e902909424082b8ed43b2ae95c6e17496e905c55c662e192a6ae2f171c2e09104a397170c2e485cf248d46ce8d984ad0946472a8d9d1bd094a46cab8ac0650496028c9885713ae263b0c76284a11d995c4eb8984ad09463d02b89cf29094a3c7ab88c4a321e95c3e02896a0ae1b432c7fc84a521a900be017825502720b9aabec35d2af955be3c3956e961b0c5c586570b8b9216f487c57098b921e7ab83cfff02d242c2239c47326615c16821816923695c0e9668196ae0348f494f84a125095bfe30f940e9eff018402f8f7ea24f018402f9126ad871a6cb615533813654cab7ec0451d855bee2e492b6aac3171c0cc50c39e2e484486191e9007a5584ab956f986ba284ab7bc31b164d5bd63c3955ca7f71e249fd9408ade70f94141557d833e34e25adc3192af92b965728b5aad6308d418d96ee8dbf1e1436f838897ef04642494ae586362b9259cc23d046a25ca587cb3917ee0c6c587497dad6225f2b78d061094241126b8c1a10a4e35c2b77c789071156162e79584addb0c5c18d8b0aad630c6cb5856ebac0a4fae9f5867ca87f50fc42a56e9821e04e29fac78727e9393e0928e4eadcf08f4b72c78b0afe227ca01467b8f1219eab71c75d0ed61baab70c5e128c55b7e9fb94069d2f0c7cb2d8e96966b0c7cb2d815d2bea590c59a56dd8f1219fab6dc6b109715b661cb839507d9306e11e8235045e2bba5b0cc1b06be0d8c5b04c1b982a0d745c44b5b96b60c545794bf796722fda4ffcb1d062a2f824bec9ff12f92d9660d835f06c62d9260dcb8f06ba306ab10d62105d12ff65a0831517f957f62f895fcadaf0de497f56ab842a087405b92cca4ef18cc23584108ee31dcc3b88635052a5aac05682269f9f1a8c29b94b891bf3f8c213927291b73f3c93b88db085e10ac91546df91be1b7ab6ac06504d51a0e2a28682ada71924a8c56d187761362a0bc54b282d46968d191ad083e4692b67c81310492a6e1af836315355b3646f94ea9b83370494f56cb8c56197ab64c36706ad5b1e11e857ead8b19642dc569791a21cc2807c7730ee25a5c8078272ad87046c24b56c182664e0ab5fc11d05c958861b39620ad7b0dcc09982e8acfb1d943b58367059259f41aa56bb86e60b8aafdc11d05d1387603295fa957b2af418d8e1c957b2a5418a8abc878f0f1c03c56b98fbe075ab5bc61f0f615ad61df80789acf005c6b356b386e604bc0f8563b8eca1dacb1d4ae5862e2b92584c31716115ac618b895c93ff0c544ff49fd862a27f2a4ac53f29295abe1b382c91aed57260d795c906a95ab616682e2ad5702c4b4756a9828227e2b53c78507095a8eb518b732d4b0d7c5af56a3ac320d7460556a1822204e2b4fcfab23e610848f1569d8c924a92b4dc42120915a66030879e96230c5c58855e18f0a57823cdc03b0f36095ab4bc0732d015a56040969380c2017c8914bef8d621acc5f75691a63253d2b30c56b2cc15a3e31a8294ad1b4fa4abc56898b3e5a22aedd5db21c900960128021002e09b496780788dc7591c371568b8bc2448ab44c5a10ce95a1e3bf8c4a982306840cf8c10ad0b171cae356818ee61d943b8875d2d01029605380a5044d5a0e00b801901dd52ee27194baad034e141395671a59a59c4019567f85922bb4b3ec215061959ee3199314acf300a409c56778dae4a62b34c31b2cc91f46b3487d0aceb04ec18854258736543c53253f98a7e4fe4a125673a40e160490655b98d4655f29dbc369276d209e3a58201104d4ede16895b8904f04949db47d7a70e209c410885f0fae235c2bd817109561b72b38c12d031d4f6e19093daacdf123434e566da88e1572b35c22f06c64d7446f9650acd306843d356678b5616bc33a55eb845657ac1c25665824a08d41b1854526ba57ae42088450fa61f7caf5557d82821accabe566387a21362b30c6b12a45597e0d783692cbb0b241aa565b84a2095418555ebabd605c2b2cd5230dfa0d84b2bc8e70e69595644588e4905f54241b0819f105d38de3398e36aca70b441aa56518ef21a8c36e4fb1a3ee3ec48f4564f865a54326a5cd4b12dd59368e891b5085a3e6ab25c051027159263fd82c491071d743b58882ac8f0e6c1cb84d0ac8b09541cd869b0b71016e02d8080ac870b3418655cb862e572a9edc2cd284d1d2e11b812527b64e9a371d2d109ad1b7e371874b0dbd59061af86fd2c7f1a8c39a563d885e3eeab14c2370a6a12b4b14563b8a3a58e610a84d8ac6f) (q (ReplayFast.packedGroup 6 0x4b743fb824b18d24cb4116877b014209ac00780632f921faa050c5990bca0b0c45681030411004e02082570fda4becab886210b921fc412d87f50f7a092c644868b0026229413382650bc217943d180ff014203160658b5d0c922d62050c04104ae1fc412d81c30b924fec32540138082095c3f8825b19121fb497d957105560cf419d86210b921fd43de8817002635a417a82f3014203140e1827ba81e030c4a841c38e4a548c3ec93be818b26a406287252a4608e441e935c814302840e189a904d319244d041c38386030c10489470f1222b2050d5bf2a761c940e192c6800b01ac628824b1a5600146eb829705420a8c6c18cbb1c0a339c02093dd26ae1fb43fa88171c1602841348db905be33c407f8d6904c61e8c1c78de107a237ca134c62127ba1fb497d828d0fe2096c3fa87bd102e4d5c15582ad0b92010413440a19c1600146eb837b06fa3684aa082dd014109a6310833b067a1a2c17682c30026003408187a904d208bc11c80c484d3082442288ad0efe501c32540059a560dec0028d831b3a0a6c14c8de71c0a32ec30f84270b92503c3958e0a800b382c00283351b42116c695804106fa0decaa08ded00d6173444a86890fda1fcc96e88c1094a33c416d8db91be609a442686d71bfe0fac1eb8c6f1bc2179ca6542699a56001419a8da108b60df41bd95411bda010444a8df300d61fb496e92fb0d1217341c98ce7049609a44528265051509a60358597050e09a4973805f1bc20f64637400586f60df40028da12a8237b413d837d06f600146d095411bda34ac22d804119ce01ac1258c511b72095c3f687f50fe64bec3de883505120a3415682ab0b2e189c15f826305e20bbc7258e0b0b260714104837f1159164e1b280c50e4e08e496342bf9a56116c020806b1b72095c3f692dd06f61d841be876f299631bc1408be11bfd0016695806b000a0afc6dc82ed04b2164c2ca42bf800a34ac15f803b2f950afe12b8d2a800b34ac03587ed102e0014be28db8800b0bb469b8005057d5f163f697c50b265f42be2c81725f60a3400897c505895f463f6881700d6165c2cd86230c4e188416082f50fde2194628827f1bfe180c3c4947eaf9f54d4be6d2fb0fda4f72050c0a11bd95f2e13e8c6e97c3382c37586d717c15f2634692c6af8f00fc0e380caaf8b1a2c7055285a0da48f42519284af8708d411c8a90af835b143a055bf8c4219426fec5e105da181445792dd102e09ac00682c29a1b56fc6868dfcaf7f093404d8794ae43092cb904e8d883611fa72cc5cf00924adc3fa88510746106cade4d0d9d1a12b42508e591a195286a5088d49cb353b472c5191a4be1284928501b80da474c8e484a1094a46d49f29022a02f464480d84a1202d464625684a323215ef62ea953c8887110cbddc05301b55ee62e1957928c2372a245c48b256d227ebb1889f2ddd5ede0d882410a9607cabdac52b11c1529629694a4af67038c3f3487f911621fa3e8c7d102e106d60dc81b4af17012cbc556a7847e0642a22c735288a5a9abd8c8ed2f5f2364b28566b862e59aabd5c1bb28561254bd557ad83765eae38d8354af5323c4bd3c847070d5e962a293beaf471b04270907a836b06d401957a1a9120e12bcfc21d09b15e7610b851caf371c3c28e542b837650aabccc7130e2e16e2b3cc0192cf15e462b685692f2139be2538e6eaf2f18b43178514af1f1e3c3a152f380865e3c97983a2af2b15b42b480a30c52100abc9d3032ac6387a011c02302715e4642c930310c6212c1fe800307455e3e2b685692f0d5e3634582c0af1702ac01957898ada15a430f83faaac715b42b59562af0f02741fe5785a60654babc1c06107655e0697d809f051a068c3ca577f8d220b0aa3ec55928f95df642e87f72af102162728084aea303a4ba84d3785da095c2ca87ed0b3634dabbdc37d0d861dd272bc0b51cad4abe9578272aef31b2426b57778d2e1a4c3ba57758d8a1dd434b84d8aee7127486550f1894243c2bb8cfe91f86126c7ed576f885655cab66c22b045a2a229f3c2390f0a5b341c447318df614ac398539da73a15e26e3c0e927cd35c61b18d709b8b371c6e28226905b1e2c416576d8d7e1af42dc576b8cd24dd2b62c6552d89501611c9404aed347248e984a123690ca636183292a195d9e35886e0aecb147cae05405a80a03e2308c1430d621e141c488410fa6220446c896f29f2129436e460b8c1618426e8c76309c23742bb1c78729fd5d8614086ee8c23184499b575f8f0253fc44d889d11b2232436d87530d01021e18d8854810b1b0426b4001810e0004042575d86d2538206ac13701aa07dabadc62f08315d662fa8774aeaf1e44275858ea523126c2539290aeab08e4b93575384720e1a407c6690cfe203c15a57518cde51acba082b4ae9f14ac241928cae9b501407b574b82a2063a3e6c045256e1f3409446df84721b7ab88d71124915d263339726ae8f0394a1157458a561a8c9d2547d86f251f2a6fc637082150fe1ba8746905b08f4a1f48118f1219a440882b303fe080ca6f481190224d14416883d068a07eca0357439cbe51acba0c8711029507e3c4941f0705556e124805f2ab6095aac3c7872b0d5cf61cb973ca9e702d46ce94f300655cfe1af8b8c91eb148447a5605851e5812b95c6352e555c5e2e79716ae1f07acb8755618c7e) (ReplayFast.packedGroup 6 0x1b34b124bf79b2a55ca50fc5072d85164e5fb8593085a287c77a842f22ee106c42e8c1507ca0f442c0917922e635ec6ee4c158b2610b48ba4bf7885a164c3fb93dd2139287e216859318291fa608c850717ee178c26285af143d121e03085df072600dc2de824d0136188445387e925de1e8c243952e982b0f9c8ba4be18bf209d49838272943f386c1134895aeee125a390c0af08da104a311c50d29bd174e28781dd0ab9164e21383db230a0f6c2c9901907b610bc8c9841b07b60f749f285a10b4636348ca83db07be0f742e9838f084e177c8c6919921423be43908689016a55dc6a7913e8ba70f341ed91808b27106c311801b260a174c2d080290b26109c390c3db0e424652311c6230b26109c217889507b646342529198912b4dec50f84c1112a2f842f183e123112f861f0919a943f46142f19192912b4dec25b88950bc6287c8514895a13e22548bf4a1fa3062256bbe952e8c47164c20d85af0b464c1400c86228fd75df46ee4623884e188c390c41b079a0f6c8c090a1230a1054bbe845f1bb9188e1ee83db2329164e1ef85928bc7141c24b459387b63be21f1c4ed01410c961218151064a345a1d5c5392b810a9e0a08c752c190756334930b26c1071618a972482e7067c1b081d4802703640fa400f802636b4aa38e51001e39b424e8e7e801f004c6d695471ca239fc0078ddf05ba0712007ce7f002636b4aa38e51001e00140b981c52b2a168c15341739cfe004c6d695471ca2003c0028ccd02e639e422b81c5894a34220b9ce7f002636b4aa38e51001e001439585c5094a342402a95951a7a168c9f283ab08365bfc71d40139a7a004c15c81c502e60b9c6ef8d93066a003c002839500d61da41bd876108ae39e41549085212a1724310859f0b4e174cbe08e7f1ce61a2c39585e1143e34020b9c173002653da0b9c3e30076320c08e8e6d04221d842c780131bbe07146c9833505721da41bd8e7f05c61d0c3968313030e305458f878b02e50f8e73682110ec2163c0098ddf038a364c19a876906f639fc3a188950e5a1fcc60a88350a720d920e2c1c500820a6466642a788b24f920e2c37b1b3a38ec14d8e790c3e071214ec09d039a109406541c58722004c6ef82b9001e0014035824b0b924adc3f887f704b639fc173868b25ea1fac20d85e12abe39ca009cd3d00d6084410c821f0446004c16f8dc505da39fc2e6800f000a01541b982590fda4b7440b8d69001a04241358e510bc25a8473983e3032d004e1518e79052e364c69e82a1199a4f743f692fb06e60dd41ad82b918a601ac1be809b26ae54d4156801306260b92007cd3d053a36b402485cf001e39e4629806b1cfe1a2c15385e31bbe22543f687f325f6205c46088350b261c7c35487210d160cd45f08fe726da0b141b282f305ea188c31382ab020a071470b4593801e39e42c987218536364a2c9c049112a1fd42538e6d0fe620d43de87ed102e4bec14e8dad0d16003c73c8c5300d6026c19a8be11fce4db49b182c505e60bd43118627055638ec0828593088a360c6fc45e3801e0a8c73c44498ba2197a153cd3d001e39e46668449054e377a224c00f1cf20a7c6c9829d1b5a012444a83350fda4bec9b18e3b1b06112214ed5471ca2128473f400f801e39fa132d7cd2a6d003e2e3838d00d6092c629837b09423944aa38dad0d1634f402482651bbe003c6c98d9d053a38ec666861f083e02749ee940f0fda1fd43908725261222943de83ff0bce17942f180c701ca510a007c2651bbe34f402484ad1a12129c73684a11ca2551c6d6868b0b8e0e34035824b18a6188495b87ed0fea1fc440b88a50f7a096c2f085e31ce6375c6b4978d020a0cf46f08ccd085a54ec00786509bc3087c108970f05be0a040cb4dd780d6087c111821104320bb416f8dc484cb34f402484a11ca2551c6d6868b0b8e18fc1c6806b04961da41bd876106b61cac12f87410fda1fc440b825b1a3238eca988d930c420cd45f088a504ca2eb26dcc72b2b2d368602880ab19d5360e25084a71ca2141c7364d4b8ae651ba59ed46705ad0d062d1865e83ff067c1a040fbac362cf207ac0f503fe03ea69bc1410fc921de10a8354896b4f8c25a88771131140e9f1948d0a0534ae1e8847499e31c54b294ce78ef65b4a65dd3eb27bd31be99e946c98a306c42a892ff054a07d25f0c68b066a0b02378c6c30de12d663348abf8f0e5574bb149a9a36640824d0d6c31b6525a64b489650065254624194f882e705cc4a3c2352925213620d839504d2018a3ecc1092efd192e2e182588b335a24b6545959fd61b5c7f743eb8c5e105a1ecc60d0c2616e21bfc76306a90bc64be8a37147a27ac4b482350ef256e2177d5ff044d0b2e12982a8857f5b0c171428b8b825c7a144d1b52392128c811427ba3224862134c5b10b4a197a133c6c30619070e165830882071e140a18d4b2ecd0316a4081f0814302540ca40638b02236a009c04104ae1fd43de87ed25f6092cab8833b067a0aac009806305760bd417982630f4602844d482690195028631085c90082095c3f8825b0fea1ef405080c5018608b499682090ef622b2062c0c7085e1dfcb2c40a18b9209ea031c6210b92010412b87f50f7a0314031940f01862afa031c00f085e08bc9ae877f2a85003e02082570fda4becab882ab0c4217243f8825b102e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4a4957c987320e6c45495230df65cbabe2c23b26cd557619596bca3670e5c1cd86b10d6646caa59c369296521361ca8399109a5572bcdc0e313a547fe1cc839b23fd4ef61b093bc93df0e5c1cd89ef1b6628fa8c8c397073646426b6c783072e0e6c36e8d6d29271acca49578daf1a2554bbe831b0db95e361b195ed2ca60c6c4b8577f872e0e6c4d88db3138d5df61cb839b0d621acc8c2576794a236cc4f95697ad2e2262babc7910b1d5cfe3c5877f14e15be6b7c899c90371a4440d573b847e07c410a819287c70cc41f1572f94ba50ac509571f8f121a02b8bc66913a55bfe07189bcaa2b0e541cb95150d015b66210921ea617025498551f9884247e2b6ac99d142608fc09994e4ada719743a04d579aae5d4ab41c0c31c4d59660188027005a007c4aa855512d1595e11781a103a5594e37d877f0e6958b604e862905195376a6e9508a50b086c3ba4e7f872a0e6c9428e7f093e12a491756259a123eea942c39507364a12affc6c30615575e96e94f29037042419a82c510364d8aae5c1af06a156ae93484a124e551661248041013a5162ac7c2490b92187cac75597a61213caacac1eb29bd4e2e1ca8399271648faabbc41b2abf00b400f80daaabb09a4a74d4e92aba48942138fbaa6675cecaaf9225084a3eea942d0692086126c82f51c98dbe0e6c8e4818720bd33ae016801f08a633aa401d28510060e6c97ed0ef094243f2942c80307320e6c68987f510a255d497e841b005a0e5400f839b01b64cccabb841f054a4a12999d33303d63f9aabbc399073649a42519056aabb107caae4803872a43341cb92190dbe0a0413e8277247646d488c85df0b8609643f687ef25ba219440194f2aabf10742158fccaabb10b47e655479e4254de79c84a11e9121de164830b06121d8c43b55318b8e575a9c5cfe3269f1084939533387320e6c20e849b24d14bf6684842121bf437c93952c18cd226f2887c66913b9437e1ca8399073648942509268995b4d3c04148c78ec61d64376479b8f1a1bb236fc397072a0fb4463847d0f3632b418993d502a2058430b827921be1b7c4f550df872e0c5c51b92c1221e5a4c01d956704ad1e6e1cb839507da185c463847d0062009c016801f195a25f417586df12d20c6c51b46df872e0e541f68cad0bfa09e436f88c708f64b04b49910f21be1e6a887c395073243348728421083e4bf47b950df8f1200ec12b87ed0fea4b743da80830636277452586690d0223344618871268a3884a798dc6995b0e5c1ca83ed04f209fc36f878907323c1c88791b5238646fc8589693007a179cac285cf0842107c2458d8f0472437a36fc397072a0fb42fe839b129232b44bc861704fe29dc18d86df266646d2656c397072a0fb446389490bfa08e430b832514ee27ec3c28317195a572a960c39507323c84798841f08423d1c1528eae918f0e5c1ca83ed118e29a42fe878b2d8e226c45188d9108e500c42a83130c2e09e453b95cb010e27ec4bc93ab25820b24b9748c7872e0e541f688c70c2e4622463c397072a0fb42fe9531128608e41cd861704fe09e453689d30cd2038c34088c7119a233c46c87df0f92211cae580f701f25bbc4fb80372d260c6c04189750de606549d592c10fde0474164899d04ae4e2c9df8a12aa631e1cb638787072e0e541f685fd113a4b4c46486810cfa198433486672a620e541cb839908fe11d44de892701ba191c324823b01ee36bc2169224aa631e1c1cb839507da17f444e88c90d025466333866908ee2712a79c5e72da9537e1ca839b299f4f1491f906f09464a1aa49ca031b66296aa46c54d1ccd51bebcf8474a8db1d943a1545587320e6cbcd544381c64fc611d80f6a7d708eca6793e2a6db19a49f652ff82a64bfa9abc5491ccd4cf61ca8397133a269427383eca617185cb6c52ff872e0e6c26f84d2a3ff25c4a158960a3970e5c1cd8141028646ce4fb8db314a5466e6d989eaa32324ac6d9893aa31b1e0c2bc5189a31229b43c38a76a3131e043c18a68a30b261c6d989969ccf0e641cd8e66a2ff199c9fa46b98d7251528b9c5450a6e26720b9c0c302e544fe16482e2a1d747fc905849b23cd428e2a58e6ca13f0e5c1cd815309c6134a842c2432ead362e0618d8aa043153c7364fef842a08340f94fe7872a0e6c7db4fd7a46212948224fb7a50248e425092989cff0e541cd92812472128c8344e7981b21172739c31b0c2139b60d894b49ca315042948a649c8b08fc09981f284cf0b2413347f9a9ba1fe271dc6fb27e21de435188892cad386e0d5812f03e53586358831b29f2358436e4e178c924fb2705c23f29c53816ad590ea9bff15145b64dfd86be3f3a288c7750a2222526fcc73b0e721dd26f9c4691cc137b623896829bcf3a3c2168cd49bc30d7ca8c4ddf885a10847224dd79bae3dbc02190c89baf01040248fb6883302cc20c462b8c5618b43ba4dad8cb6195c2dc4c1986e607da5b1cdad16c60d8c60c4dad86ba5cfa6cad0cd21de128c7ff4d939b3a0d9ca794d83a3965c5c86985bd21a134f687c86d721f91c26384929a82af055c26a4d17a0da12b494f4d099fae12847f14d018d821352666c0470745123e1cb83c102ae135424785b89923033cb3c4c83866a32441464445888a54f263ac23b2c5921be35881430cce0394232886f0979314e3458dfc982b) (ReplayFast.packedGroup 6 0x136c52d450589d23f9a034c05d00d21bf42828a3c80d301a402e87e10f55141628280688fc3150c2a28a3c8f5701743538505147a1de41b086a30e6a23c442394188a0b141402e884c8a0b06fcaaf406980ba292c37a806888c739948fb91e9083a4832060c6a7145a28f41188fce80d301740df85a5005a16c400f80db0cbe01740df85650d4e0e541cc97cd11b608c451e83611f9d01762318e670a3e51540cd839b25964d5c3538505133a24943c1823b27c6228c4c2805d0ace0e5c1cd80691a6e461202ec5050736118c9658925130a4d5c4ce823b0d4e1e0c733851f27c622749698897291a26442b3890328aa066c1c58955213e265c3d380f901ee017405e80c1028e1e663cc80828a0b118ca4693570a0a4f1c516450588c64d5c8c484631cce147ca2a819b26ae08bc1ae8505023a1f846ab89428a0b0d740168463291a007c1cd92cb01b6399c28f93570a0a250cae683132b3514161ca839b01860dd49cd446388c6141449b89c708fa1eaa512c6b12caa23823d5c1a90e0e15a43538397073624cc296822d2dfe28cc3d5883b0412238409d8a2709b6134a4e3c9370a0a1c1c231847d138d286e1ca83990cba39e24e3c78f0d4e26442ab9471132b15a40188027005a007c51987ab2722136c442896912a2289a4b5c47b08fa289249bc50508c625ac4ca847b005a106c00f81bf01b614c41cd893728de030c36f85811436120c7ec49958a0a25ac298846307e206fc018801f28de1b7c2c084e90272271a4b5c5050a5214140d4870708c626542ab9471146e211c9ca86a70b6a16942d885ad12d528de23194710a0a224ca1988e1143711ec26d8a3e92d711ec26d896b09065cdcb58896c93bb08d4b77496b87320e6c280926b111a0fc44408a3f29f225aa4cac50508c626544ebc4e910052656018801f02725f2c4e383f108f626524e3c39507320e6c913926b094641624b8c78506365ca2479c78511c25e9c44947ab8f020e5c1cd92c1115a1ac43598705a336289a282c4630f1e200c2c086a72722136c4b88a51127e08cc73944638d4e0e5c1cd87ab08c629a453088f50a42295c6d989fb062e57341ae947d1345118e3d5841b23121c7c353838b08c6244452e8a370ace272c49f866904765d8c5ac889727ea17fc300850391521c0438287b088c746243538397073615a438381a90a0646ccb8b88a9115a1f0441e88c3110a20ec23b8a4511e627dc6d98a53090653e4b6d94a50a0a12f44ba8463133a04ec0fe89432dde545418983e72d8123ce2b491892e2e1a9c8d988ad110a23cc4878a5312865e6c84f8975046634da487c4832c45140e8c485030e0e15a435388f50a424644359888b1152225c8c6488b8cd2249a281c1a90e0e08ec6bc86a72ec6225c444823b0ad2106c38f85210a061404244888b121e275c35988a90cd2271a4ebd763113a232444b838b11ca22a433f95690d5e187c30087b091175d8c451889704760e5c1cd888b11ca22a435584d902761f94071977e91cb19a4bbf488baec6225c359951911511eae8c486a7072e0e6c2918a2d14664b04514893311ea159c290870727be286c51345238d4e0e5c1cd852314d229844eb894911ea159c0d480e30476295c63a8db3114627ec69b8757a13e25e2291cd7b13ba46243538a630ad21c1c29191b313a65c5c4a1875711ca14a407192d31192222c33f941d11c2109c529880301ee138c11989748a4706a4383856923121a9c1cb83990a4615e4451885f0f5622b4330866908ea249ca3780dd11ea08ec36f977f138e34dc27189588f571ac4359977f0f564642531c6a7072a0e5c1cc839b14ba272c51b893f0a6a159c2bc80e316b219a411d8e27112e22749f6934511524b4c213842d05661c0407c9215090e488a52cc31710a928de1cb839b0d621accbb34a1b9b66225cae289ea93bb46243538a45149229042b388f50a421c1c4f785790d66217c4568669138925367de8fd909423fa2353c9dd129a286c52c8a6d0d4e28dc29a823b27962274464878b2a4a29da50dc94d143629da525c39907361474716851494372964536910f0d4e28dc29a89dd134b55a4323878704764f2c44e92d3072a0e5c1cc8e2701c610b421380f9298648546ee8917a602372a353ca5914da159c48b838b14ee462488789a5112e22749a2886d25a6232435388a913ba253411d93612a4a038c5ac862101f216f42ee84770c0a292c457942f2606229435a952e8d4f1a9c53187071436269452c8a6d0a4229dc48b89dd276a0d6c4a68a7f87161ada4d2ca5914da1a9c5318521231215e2353c6a720422692353ca5914da523453f853707360e64a158a1b0dfa13c453b910f2312106c48b838b072a0e5c11893a706c2067c44b8899297252549fc882b10da1f6c35386a10c82512c9de880301361294256847707ca48cc91192171496118c96f4a5988f611f45258a3728de1b7c2c084db14b2546c5318e672fa1546e1cc839b2a355f4651b8a77072a0e6c53f82690a821924945924309424a92be5c581100551be1f38802a70f0e5c1cc839b0ec61d94a37482192865e6c2b488210f4e5f2c9c381a90572536450957cd872a0e6422e88db14595f2e4ce894303425e6c3d34aed9136208c44b892515da1e9c4c2c0e313092bb60cd81a913122bb4b0882b92c1a261aa49c3970736)) (q (ReplayFast.packedGroup 6 0x25e2134c06300d211ec534406980c60e6c1cc805d142e50ac53089a3034214a420d86a7005a0e5400f85770f06157406d8949073e030c7de84a311d5018e20d805d072a0e641cd806905e21f84a74806304d21574a158989142626e43538781274e2274969823100ba24bc061945684d31f841cc839505e253a4031826900d2147c02e802d0b620e5c1cd962f11ca191c14a8a13141e26e44978e2716b20f9c213842d2446452478e92150912121a323c26900ba239432381bf0fc20e641ca82f129d2018c38f80690a3e1a9ca3d82851c0a20cc4e9894329a60c6cb6a897490674ed41b2883304b1239613487e105e201a428f8399072a53a403186a70f02017447295bb0cfe284c4e988c328f64d141429361128523961cc839529d2018c35397172dd60e8436b95c08fc309a4034851f0836017431f829b100616043f0855d28f6284cadd866913711f861cb8399073650aca2a8a13042e56ec330866708ea282a178c26900d2106c02e80b90a3e00b400f829901b6155ca3d8a13125e389c4dc426980d2106c353839507320e6c13482f10d4619241d0924b2526128c675907885e301a420d805d07320e6c510942b0ab6240c2b1406988361a9c1ca839900d209a446d87e105e20a64150839707361f8447a805d144250942418a5b1b660e6447281af29c20d443b1938709b2293c722820d07e225f48fa91c491cb0e641ca957711b51f8620d87e10a8223c44d5406980d2255414d82a3054a265c29488e5073d265e388947b1cce1a9c4cc85430e861d6c3c7899693af4b0c7ce48e580d21c444aa82a3053651ec31f86a70a52120cbc7839707362394b8b8a53133a36cc11789f7062e5c92472d5c12b760c5c472499794ba570418983172cfe27ca4aac06908360e541cc88db005a007c14c947b01b501a6733805d072a0e64507806911b60a843a348f5872a0e641cd926b2462107c94540698a5201742da8031072e0e6c31f82a5073e120c0348a0d1b660b5a1cfc39507320e6c935923108423f62034c5290d4e1e0402e83950732120c46b86b300d2461c91390e71bae0e7c6b940698ad213dc03489b891af0e5c1cd8a0d1b6627a2291d1e5094247f2282c7630e850bc6351969c818349047df8425245101a6334947e80bb1a9c06082f10a820174034898523661de44c2964113ee23b418b97ae874356947ea922d084e3f0a034c05d05e203042a086a70d4601a428283a111ae3f9a1d0c6a701820bc402e8333006216d416b85410d46009c01685b107160e542d6839707320e6c14a82730b0249e4946924524c646748b391370d2204241cf83a10bce18a4b8a45058a821de4bbe8987062e5ec4b20405d85e203042a086a70d4600c41ca801f0736141402e8e6d274a3f9ca5a8139042a06240c593d50a450176be58397073636cc17880c10a821a9c351841b0ef201742b288d709de05444c2964114a623b446c94eb06260254b6048d7ab2a4e2a426c58124e514161cd82f10182150435386a3072a0e642829279248a108420f9771054a4a92282c39b01821a9c35182f1083601741ca85630ab621340f781eb06be40ea178c6a701820e5c1cd850512aa428c4cb8a290d460bc46d98a272e9e120c2c0928685e3265c060850512aa428c514805d00d21a9c1ca839b13d61acc47a8a2725fe235cba2811d05e1235e8518a2913d61acc47a8a2725fe15a43bc86fd2cb20c64b2888d711524b0451949c784662d6a4cbc47d0a09255628286a701821de4034977d06be275c4aa831b046a5794b2845058a0a148e03486a7018226144ce4505932e39b428289970d4e03043bc86fd0b6a0ccc018802d0b621a8c29b852305ae0a548ce9167066a4e724cbc9970d4e03044c28a2c932f153c35380c10a0a261637e823d1bf9141606086a70a0a148c37e8a5d13ee15a449bca6923661de4b8b88ab11b2427cb28831912e923d6487887f2f69148e1cb839b1b661416aae84ef10050306034805d0d4e0e5c1cd89ab0a4636cc52d80c1147a11f453888f520422992060c05d072e0e6c2918db314b601a44d586a7083623c40608a6511ea23842418a71111a2204a7c89810a0a240e42681eb0b02537a478c51f1cda3942291c5230183017403489ab1cda1a9c8518a710f06159c28f80c1292627942bc8897120622a2291c05d140601a44d586a70a4629c453288f113ca240c2b480c1292622b4442890f14b61eae26d88028a470174532856900d226ac06086a729261e0c290918d126e225a060c39907361bd43838e2914c901a6353805d00d203043d58a7104621e0c29193e3112e228c42389850dea0e641cd870714ca147444c87db06ba4f2495493bf13020c4c08e8095272526163c18567292624de45489e5120719a453d48f18f0229ea3d5c47d00d1148e29c847d14e103062a286a701821de41b086fd0d461cd447888470a460c4caf7452386c21a8c3bc86fd0e6a239c415950905720b92060c6fd0d4e1de41b086a30e6a23bc3ef811d277d01a60df805d0d4e00c41ca801f07361f8403485630a461bf41b087ab14520304ba28e3b02724bfc51347ab8a460d8437e805d037e01a42b187e10d4e1de41ca839907361a8c93c928d248a1cd421084a32d7223ba291c05d037e01a42b187e1147a148c7f38a65037e00c400f839b0a0a04e44c081251c7e) (q (ReplayFast.packedGroup 6 0x228c42388d900ba00c41c58395003e0e6c37085df103e121c9e291c90271121e01681a5031a1c7c031839b09de0f9c24390611d8a114401e88f720c9121e1cd818b22d20b24b7789fa88c300f465643f987360e5491886a70d4a00b40c6871f00c6114422992351f72503c865427b8d4e1ac444d88d90f06220425c86db0bbe225c44484bd0402140437f875109fe1894103934510f2018c1c584b3095e011c2e083a310962294125824d056e2412016c1a5031a018c02e86a70062009c016838b072a007c1cc839b140e242451684f712d250ac290909f144e09ec3588933047615ec44d888110f20fe425e89910aba036c0a3814924623f6402180bb0f3a1e541ba87bb109647f41d197c70b9612ca1fcc06300ba281c0d7818d0d4e1ac427b8881121e58444f5439f8ab2286a0d2c7ab03490a7e09287d084d31c443c78268834b069423e827b80c64acc27b41a5831a1e3c031805d08fa281c38881a5132209a61b885571b5651ec14f8744834b5f2c03184f70a5a06fc0c68031004e00b400f839b272a25a409c812520c106360d2818d14e2018c23e8a3c831b06343238268831b09a424386a70d461de41cf856d00c60e5c1cd852b0df61cc40c6827b11ce118445486b10d661c1423e8269890e1a9c3518779034a0e7c2b6806300ba0e5c1cc839b145a284c8d9942b14ba14ac39883f911ce5f24230826908a249fa243c1a500ba0e641cd84870a565cbc243852b0c8d12261cc839b127e50ac4974487890e122427d86fb0c8d13ee35386a3091206341cf827b08c21de42b6873511ce22a435586b109f6136cb2344fb80c613ea323c47d09ed13ee23e8a2684f70e541cb839b04f6160493144898d4e1a8c3bc81a5073e15b402e83990736284c8d9942b14ba1bec39a88e72f9219bc4e944878d4e06941cf856d0e46200c243848913ee13ec49b84ee89f706940318a2d00ba0d8c4ce80d92da9122639184891005121e243848980c61a9c2c0858b08fa265427b4487872e0e6c6d986a70d4606941cf845f00ba009c01683991426294c277942b02a22974ba784830abe39ac0778e0a87f3498c2289266834b1a9c3c184890a6e463444d88d9090e15dc44c88d1034a13ec18983f90db60c6c4518847112e4d1442f839f00ba0e641cd864704c21ab4a1582c90d5e157c1b482e28d5f15b41ca839707320e6c9229263251a49e48ce85c10bbe11841278c950c4a22b2356cdc71371191e35387830db617f411e805d0c8e258404a82828c8f0e641cd942b059221dc9d583692f1913ee24484f98a6e57021fcc397073636cc02e86a70d561ac450688030592509c27743f78df21bdc45341a58d4e122429b918d1136236402e81a507ee27a20d2c6a7091214dc8c6889b11b206941fbc6b3062e59420d2c39b073250ac4f984870d4e1e0c2448537231a226446887310df6225c436889b10f2217c451839f0ada009c1c585ad072e0e6c13989b10cde03a4a35942f115a0fe41fb86ab0d621ab435789f1213e13644ae813b046e1f9427c81a5095e12cc89585c7008e5c82244c4870d4e0e6c1cc805d144250ac5328521231a226c46c8d6d06262204a498577072e0c5c5018db314b6120c9469287097a157c1f384ef02765b02243c6a70d460e6c1cc805d144250ac5328521231a225c436889b1102228ca49869f0d4a1e0c2bb839f0ada0e2c1cb895314f608ec0728e210cce50541fb8487140636cc1648a5b09060ebca7c84bd1302051c1909427103e1d8c8c7965f0abd121e48788a914b613ec84f8d3713010e7e353839f0d46191c527439f873e018c243848908ee28b2244c4870912191e031847714791226243848908ee13de031805d07320e6c503942b145112263538537231a22644688783090e018c02e86fb0e6a0d6c23b8a07121226f45198a7f1265121e1cf805d0d4e0e641cd8a4f141629143bc942b0ace14dc8c68a411136225c44c885f0df6220446c888911a21cc424389ef0d62120c25e82012771121e3bc86b30db622b433b8a48873f018c4b542f18942494a134c39507320e6c913926b094249e20c6c399109a49e2034c6b3062e1b72031c05d0d4e0e5c1cc839b00c6285ca158a610ad214a4134918914d20bc4b9b8db313f61acc2bc8897114601a427b84f907e222a4524866108ea427c4a480dd12f208ec69b40698d4e018c134918914d20e6c1cc805d142e50ac178973714c214a42bc889b11b20e7c44c886b10460e5c6d989fb00d2106c1ca9225244e10cc2ad80b90e220dc4a6c82b92c1a0c5c4bc91b1031a5722178c063072e0e6c1788a571b6627ec1348a69231201a41cc805d142e50ac530852908361a9c1ca85791136208c46c839f2462156ca6c82b92c1a1d5a1cfc397073636cc4fd86b3213e25e40a083192c521b72178c06304d229a48c4806907360e6402e8a172856298429486a70d620bc42bc8d6529de226c4bc8313110221e411f84bd096604ec08e819307ce4e0a178c6b107360e64a158a610d4629ec388965f13f6243c43e889727c109a6031826908f62922134c06307360e6402e8a17285629841f882692e6e136c86f426980c60e6c1cc805d142e50ac530852924d61604934406980c60e6c1cc805d142e50ac53085290d4e268c0d0806914d209a452483f11006136cb9b8a5709fe223444084e929f2) (ReplayFast.packedGroup 6 0x197406c82ca89ef094c31f8649055203644dd435983760d62118c53f0462047412982df2bda21143ef93bd1ae226d4a2389c889770954129836b276112e63c2940487e705043e98823058305c4b06811d29ed05ae34585e70b9600f41c6805f04960bb4a7988010ffe4b8442d87b510a21e8445395b31a1e02041d18d69058219ac1f980e502d605940d194ae895f02ac98d44898bc2170c30244878efe550c1c143f98bce5c821cfc03d11ed0e6629685450a7231121acc25504a61c6c1ac418d8a3a145c387856482eb3a741c040279e063c142508f0c803f0e64401801f09ce250c401801f09da139c4ba823523960634b8b80272f365bbc420883d0fa64d140ba807b0c2e0cb41418261056a274a1cdc4eb28e10e66013882c872f14d4ae0418d804e06344168a68865313ac19443958d76243a1c5d3672a010a7e3348c6f2db9009e00f802709da4c2a013c0271242009c0c6897512f25d8c44e88c925a6225c9a2878704765b941ad89592a4a4d84ac8863f028f0a14018c0b90551009ea378313003e009c2d68617006209cc1414031803e1b0c00f86df0c2e139c270803106261b4411a829f028e0e2c4a1933d2df2099c0cf81252e7e29c48b98d56871708d400f96e527920d7c13389aa853f24bc509878b0afe225c9a289b9142e52ac14141498cd205220a3c235003e051c52982672dca0d7c52d4147846a007c1cc839b0ad6050c0a389432f36099cb9f8a7106be5d4c422883b04125ed40cd8a5d0a3a09ee3ac86ea828f1e2cb728d7906be09ec53281470a3e39b213dc01f04cf1e343754147803e1b444a98a651cda153c14189e514f628f41308dcd0cd22692018c3150062051c49589b1031a27dc1cd8399285627cc199801f2936148444d8897113a22049a2888925a6099c27089f10286120c25e84bb0e9e1d4c27e9375056653cc3fe92db26c5099e36f807b112106360c6801e83fb0da489f41a58d86139ca86418d89ce200a0a4c2610569051e189805c80c706846a1405d86ce44fa018c235062a0c4c00f80310d86018cb3f805c80c703741cb839901c6039403189c480bb254c01880dd06260e5c1cc89271292222c02e8063acfa11d202ec77f003e080c1cd8399285603a452089ef04ce0b2410a95ff04c214ac24193b9111e224c409884705620e1c142835b06a100c64d880e3125500b6361830e803f1a9c016831b07360e6402e942b03fa00b40a382370d4e1e0c2b38161034a06340188395003e0e5c03181392efa26640a4857b1136236436e93c509de36cc4c3814115d9018e02e818d29b20ae4388839b073250ac0168147046e1a9c031965f04f627cc422852110be15ea13dc147005a021c3534063846e1e0c35981410fad01760fe802d028e08dc3538161034a0634031805d072e0e6c503898904f652342ac8a0f0a4215ec44d87d3053e05c408e8e7f09de0ddc7f784d9056f1d6c282429f805a0c6c35341fd8d4e051c3c1802d031a018c02e81fd140e4e9ca46889b141e220413d874b0632254446b427b805a01740a0814311ad07f6018802d02c2007c0df8139028e08dc3538783034a018c1ca839707320e6ca1581fd0aba049429c8e4f20c2411427784a11b662d6c4f541fd831a1c441cd86a7028e1e0c0168161034a0e5c18d88270e9604ec40184ef06b613643ad96d30319051e0d289432f3600b4119818d00c628b4a468a5d00ba284c38891cb0d4e1e1418d8147133a597c4fb882129a1051e2b4829e805b0634016839f031a00b4a4681a5028e05260a485210a7226620a4c99d0a5a29720a3c18d005a52340d286a7028e05248d989751286267452e979b04f60684116856903fa27dc487814b0fc507f619081a5031a01741d78a1282931e0c2bd93a7047624920a3c1fd028e052402e8483091206940c6802d291a2974488836b139629fc53041fd83fa069413d85b5006216942d885ad003e0e5c1cd84ae83fb069413d81470292228c423909f127608ec0c686a714ae0cac1d796ef062e27c20a4c18d005a523402e8a0f12c2120c84f8a0c828f22643ed88971112226c440818d005a52340d2871f00c60174353838b073607f44838a131312283c49789610f0608c40d094a5213e13fc3a786ff0e06283425c84bd028e052415b86a507f212b40e880bf11ee516432e90f2856f236443c80630d4e0e2c15b41fd834a16d401885a50b6216b400f8397073607f413d8487095f25b409c8db3124208ec2578313113e25e2257c395073625f44d444878d4e06940fe827b031a427c49d823b06560ebc4f88317113e295a1d7c36b227d09ee4ba909f14a507f644b8889268a226c440818d005a52340d286a70d6212f4103814b03fa25d44ce8a5d13ee52943a8827a856f1b6c25984af0bbe1704023934c84f706940c6836b064236d4b968261050a0adc4e941fd8d4e1e0c0fe805d23fe0634016948d1136220435386b1097a052c4f98911040e12e42b5889710da21e438f838b08ee29845208667282a0ebc454862504f612cc08e80952c220cac9c9427b8d3e1a942ce41fd8d4e1e0c44d88810d6212f41008897111200b40c6871f00c60e6c27f85010c4a1bfc13d83f903fa1b5c24383e507ce4a2479e8451007a23dc947448787361b7c1f4928283fb12b435386a51136220435884bd0296051c0fe84b9096e)))) (q (q (ReplayFast.packedGroup 6 0x38da2f4c01f0bd11f8e00f94f48257007c09547e1803e525a3ebc01f11f91f4600f93368f57007c96747a9803e4b323d0c01f25a100ce00f80328b73007c2dc475784aa094419093aa8eab08d49f9474f84324a123a5c77b29091d1611c8388870b1dfc1c246df8efe378235ec6692e3d1abe03b8be08d07108497945f3847a227a2d6c78b2d8d0c9627483248517173c1454443847a5f0a0e1c0ab088505560aa81c288831104bde450186d65cb227dc22b0d05137e18d95e0897317cc80741ab83565aca1cdc0ed2d690bee35e964e83374dec965402f897213ec17d8931005e1b7c4a0402f84620bec4a28669097200bc0cd85570736247411a97270c7e1d1a1cdc19b0d5e00ba17dc4fb0b5a12e4017819b04720bec517874504821e3c6288a5f0ad206a428084df07362954539852911e51406017819b05f613ec51787450aae08e411880e312ee1d2c0fb80b9054a1404b5487e68e9725dc017819b28e204743a5875514e51d2e11c823101c60c6ca54814309b629523a2c4b914ce1b7e29a93b48d5f13a4a3844fb805e13ec0cd45ad84a609540cd93b10b5a02e4118892d01c612e4a118a148b5b0954129819b276224b425c8231055218fc50a86692ea916768bd85931f15137e26f94708a0308c4071802f03360954128855728f259d43f344b98b3a1d140178255033608c412884b90d5e1d544bd894b14e608cc33485ad2dde0c4c4fe8283182a585427744b98e8a095435784b90a02247411a831b2dde21041f98929063e0b8a280c4b905f7140411c82fb046112e63578785046209444a2897701c608e418d838910820fcc25c89f900f60c7c141459d805e066ca388745046209443a586690d5e2ce43aa86df1296167453546df8eaa1abc017819b28e2095412993b10f421b7cb77884110461d3c3ab83f312391d3e3a782308f431abc017819b28e2095412993b104621e84508894112e627d418d831f29a60cd48b547a18eae24743cec31b10591d5e118866904a2167607185ad10aa0c4c141859d2ec51d5612a832d05c51d3e508894112e6534c19a960c8e9700bc0cd947114ce095417186af12ee08f4189885510820cb418f8a7307e627e23a2c2552a7d1c0e38785490e8516d63c7945a805f09542da802e85f719a417d46af84aa16d619582e285f716b4b7742c7a8064d1c15a42058a3e1d1a0cdc2310e060c4c0cd8a79129e19a43c4823905f5066e381819b047208d4195891c83371dfc381831304aa094c1c4819b0dea1d4437e8353142a16b4496419b8e060cac3bf870306260e2441e823103360814163866906260bee2d68388858f0c7c4fc4205846209541288945125219a460a85b50d5a24e449696611295066e3bf870306260e240cd8841108a0814163891d065a0fcc4a542c7871216b411880e3071221144bb8141041255942b38a4708f6299a102c2310eaa19a44a2897701c60504104419b9082208c381827d062608c412a82530402066c1a882050ea619a450a891506be068c0d3831f13f20bec156908b0d5e3ba2102c25504a6066c1a88205040620f49a2877f0e0609fc13e8231056a0acc45485e50e8a1d2c35d86b10d6a1d5c163879d06763bcca658d990e9d1e764f386ad14310b1e12a8ed12136532c3fd82c68eaf0d7c18f89e6858f0cec08282c68e9f00ec12b474b927216b452a4745907a4d1410182310566027c15a825504a6066c1a88745120224b41af81a30676426c3578ef28e8b09541288c15107a4d141018231056a1dfc10288a90bca094c0cd83510b5a27e450a86b305ea0d7c84d8ef322de1cde01d94628b5b210c46488450f9208c412996dd0b5a5642382c8c92a491c0e12a82e28dff20f49a2884501c608e49ba82f704111be63bf97532832248a36fc315062e25ea143c343050e0d12357c03b2ab51ab612a8251064e57fa353c84510e251aa335c0432a75191e3488e931ae516d612a825104a60d4c1a887632c1d16c631f82a88b5b18fc0184287850e1ea2042c153010916962fe8282867b0cf417982f5258d167644e807b27f915ee07294048a7f08e4b77452fa82e152c3ac88db07b6540a1f8c6fd0a5e0fc4a0e45058a0a264c4d386490a6308e4ba4450581865d1ca1e8a4c870b0d7cba942cb90fe2382118c25513aa08c4165898306f21404173813312ae08d41c289cf0aae1d1c31f97250cce11ec4e043858596260c11883790a020e14ae0450184aa13de18982e2870b08c4165898306f251f44dd85350a52273c4e4878f27850b2e11884bb136a27543c48255045e0d741ba82e705c604741898385108a1f7c9df851f04621d1c32e89bb09fa14c44e789c90f1e1c3c3a1423193c213dc4c18363045e275412a85012bda211442187df1192141417382e3023a08c44e782cb136a0d644e485332cad0b2e1b1822f0f12067c9df81cf0a8e02e44dd82cb08f218fca7889c08a0b278427b89830a020d9c4da85050a7e0cac4ab453f845e57b442287df06c6067c3414505845e57b442287df04aa0b9408e97a48a0313dc4c189e104aa0c4c17182e506ce26d40cf811d06c608bc2a28d7489ef095427b83132d7513de4f08501136a1bf41af89d50f1209541b984f705ce04cc4ab823526ba20fc46887370a6e150429589cf1376272406c948e8a030954129836d2b9513f629e93b489f7) (q (ReplayFast.packedGroup 6 0x1b443738d1118ee518a487c0131a1a112c20d80131a1a15bc2b8959904374f743f8825b0b9256fca088d870c3e56846f54213823a004c686856f0426086c2b8855b0aba0de40f84701921a1c041ed8c728e031c040808c5b121a088463088bd0316243a080c101122f004c686959318e6114c4898c610e0312b464d4101921a0f946888c7700263434ac9856f0ae6114c08089130e021cf468384ef122b1b44a31491380263434488c56f0ae234ca080cd1102022434110816103161c0439e8d072ace55e2487c6e72711243664385759a8200ec0098d0d0ade15d448685cf08fe106c229845107463344a1d8e7c921b004c686856f0aea37dc225847e92171fbc4328e328ecf34eca768ce0844b35fc70785cf1941088610982211216089410d8dc507b61d9c6dd490b844a0884109821b19de37144868dbb12163752486c0131a1a0f84ac988bd196d242ea7684a11b85242630785b8920f326c64084a118e523163448d4e91230e44b5b480b885a56123d9c03b18d51d9e2568dd48e7f35542508d2e85db0bb4a7947018e02011c01e8c608e0333d401c8c728bdb17b41e5466fabae1fb2323c3350c8d004e3af87670a3e004c337873e8027004c2b7857107321c04290852b17111c062b8856f07322e0c29b8b808cdf1ecc33794ed0e0212ac7384701ab7a346c25487008f6756f424e849b0e031134707466fab7a39ac253844d1be1004e1b98012858f19bc1634013ab7a147c109821b00251bfe29b8ad88df3047445e46ed8d4e309c2958c308d4f14dc2908c2a8d2314e42908b6a8203017c03081008c0f1a243458df128ca368a2d9c4970e161d0a2d3c5552a1512fe35d94b106b212fc348964925cd14be06c81f68a0b1dac3ae86ec87e30d8c1af8ae686b31aecb114287922e54ba118c2d705b2511a015c02f046200ac1ba894e805708c4015802f06e60dd44d38a7907e228ec017835b08f25b9c53742318e3e00ac23b847b06b214bc118828714cd08c6118877d047614ec9f1889d119213d4282452f805e28ac1b9945113190d66017835b046224c44a286690ef619249af867f127a23141ac88d1125a339c2a3837312451416017835b06e650b44cf44f58ef61924a9243f18f1200bc1ad823101864c8a17bc7b92a750af637d8533090d0aee3c38680850f08c4334802f06b614bc5374173845a151c0b942478a7a5a0a015c02b005e018e1ad96e6805708c40158669005e0d6c12380630576038c17b82871486244c537856d0f125d54a1182392ea619243208845107a1f24438934511224ffc7109361056a1ecc01b805f013a0fc406584f504110a1e17b82bb0056018c017835b050e141415e428785ee00ac15d8063005e0db423e82870462038c334802f06b6293451d87892eaa508cba984270d4d0a1e3bd823101c619a4017835b048e5d54a1197530c9219143208845107a2814511890b0f9221c49a2882b0dfa15b444893ff26c20ad4454803700be0274143452f8c925d52143c0cb050e13d6bc087b885ef018c01784f505ee0de44c944f5805e0de44cd42f784620aec071802b00c619a4017835b0a5e1e24baa94232ea6211443893ff084e0af623e898c8577018c4918373005d018e118802b0cd2169c0318935125a13d44a7877b033e08c4074856d005e0d6c12a8251045e0e1c422883d2aca4d14a91813b056a1aac17b83111251018e01783750b4e00bc0df802b06b608c428280e30cd2091c12893fb0f125d54a1197530bfa16f405d80bf108a20f43e49345105622449b082b500f6017c31085e105060cb418f832b0b66018c4868a0913da542415d82bd2621018e11880e30cd21e24017835b2ea620f49a282b5108a1f24448805f26c221c4a1180bf01765d5411682470ada4ffc710839100c6067c0ce880b2a69018e11880e3005e0d6cba9883d268a0ad4422820907e2257c031895a8b6708b411880e3048e287452689190f6229f4500897f033e15b438095dc8b4f0d9c01740638dfe548a015c02b00c6267c533852f14f200bc1ad93d68a5f0de401740638056299c017835b278100ae0158a4709ea29e44cf82310cde15b40318a5f06b2285437e819f128a267c11682310cde15b4017835b04aa09443bf86f9108a20f4ab288a902761aac37f831113f1018e4a2899f045a08c4071802f06b6169c2d981a10df61dfc37c8063107a04ec45486ab0dfe207c4fc44f586ea00ba1f8c1430282181a015c5b3005600bc1bc847d082a0db411885a7128a291c5178a150cbe29e4071838509ea211405c883b0a5e0fc452f41918f520642038c07500e124160619312920706ec38d83672cb924060dd871b2a1e12541aa48fd8a7615f247ac23f272607c2479d1ab234e126c8d148f181da00ca472c32129210dae1b588891b79238606980cf0f41235e02495671a25227e63683b491271c3c3a047b381f203dc0308037013a020c3d980ca8c1314ec70b4607abaa53ca2c8c6090b22181a447c5f12eb122362418d6085970b2c1ca401f803e364a445c01f1b59222600f96c487b3007c1ec487f803e5e2a43ec01f2f8121ae00f9798836b007c0da40c5803e031242dc01f2901182e00f860a909b007cbb64833803e50c2413c01f2e05208600f96aa903f007c74b4803803e2cd2012c01f00491ffe00f96908ffb007cb3847fb803e) (ReplayFast.packedGroup 6 0x28ce5198eab083e3ad2519c42d08423cd2517c0b10529268e9d289a31fad28ae29a8a2a945b482c85f97b923dd1d9e08c8766945714dc29c8b72945305040a18bf0944f1df4b4b93e2933b267411040b38166104a511c5090ab528861178388943b08aca144a1b825e04dc0194a19a68a371a50bc4ad094a47821c1c7850705285609a812d00650f8603583e094270e44ac74921836a145a10cc2191241284610a80b70f55283e42d82ee941b0b9c505c495299d28267d28fb309423ea248bc1b5122d281e17394e505ad1d560a08754940b089409c494180ce2502190c2c90641280e3488c270a5a2db2348c5350d2128063c2957c92d724e44b589fd80923da24fdc6c90bf5265e36489968a4314845c1407580ea054c1e549f980c2017c88843f9871e0fe24fbcfa7084e4af24fac55d112615924f9d1ad1f2610b48d145eb8bd61b3a4f8c3f115e927be03c885a93db15cc17346998d320b8a4f5d6ed17d127a6363942693cf129490b49e589563c8a4f0c4cb0441123ea5e848f2a3927563c086e093a7172c2e795612211273e09a87fc93971b343eb49c98e2a1c641ec49bd8ec626f24e2c4d30d9d270642686e88bdf17bc37586c304e526f631e86c692f300844bc49bb8df24dea4dccfdf0dae3f8a4dac51911b526c6359966a93571b1c11049a786461baa190c321284d269625487e893471fa425693a4933f18b438a85b8933b352c36485b893370c5c55d4999895a3f8a4cbc3c10bf51336266821a8dff148437f42878dae0a1a4cac86b2cdd264e37c899182324dea4c6d69b20b916167ae8f67083e3d7a0f3c1e70b0a09124c4c989095212ac8de4989a36e12b48eb4987894e40924c1cb8f0a6e2e1a4c0c4ad095648e2363c6cb0d8e16e24bfc86b036a146a31bc637044125f668b923c92f7086c6a5815e92f300a40af4977a15242cc2548ff492eb02b40774973a352481436b920892db2e7c18a8b0492d7010c49c49698dae47aa4b0c84d0dd5257e0be81850435257636b85bf18a5256e2fd87d092b3252c3b1826692af194ca7449558d861baa4a9c4a7242524d649a8fae92a309840358573060a18ac2dc494f831a15724a5c78d0e81252610b820f03e509ee3b1827a928b07940ef821a92872b343518ace9283057c10d42d585aa16e249fc2d105c524f625391f0927711d423f49398b824baa49bd6670bd124d636b8fb292670f84139493190b6086a497c10f006524b61bd82cf014a00ca495c7a9265124a605b8032924f21ac28a49259ad6095a07dd61b162203ea491c31517d924863b4851a923b543c6ce474f8f42134a0ecc61f03b10d261a4834d0551144e289874e92331cbc327490790d6146a0dbcf69216607247fa4181836e06cc019417980a205e40c080a5120e036c0ed8066922f02cc20b44458ba2111248ac20f2869244e1be815104352446a2396c2921f102c38b979d08e92436a6494132771241e01580a500a204ac06d42138a8a084a45ec469279d2256039806f0435223e2df92d8900f4eac3ffd5f509291fa63f487ff20ce129c82047ff8936127482547e9ade241ca3f0c0b104351f5e18f87fe8a33105420986370a311f3e1ea83e709ad1dd6b838ed880e3172412c4011802201c23b6c011111d18ae008862a8a2300442884767802222523afc0111bf10bbe00882ee8e7f004459e473d80221fa2380c0112ee9029600880a48df30044bbb46e780224aba303c0112ef515d600890e88ae70044a3345718022538a08cc011023115be00887e089330044a3440678022019a1f0c0112709089e00887d6844b0044403422180221dd210dc011044d084e3bc963e825308bc1ae97a1277d004e31d80b5086e1052008c213002204a41f4821b1caa128c0098d0d1a1622f466884531221086e094821329da3a042568d0a8427084c1ef8010842737dc094c3e7002104062f388a4802304a46438129042604a40088c730202561420d8421120e569c63d4011843604a4008831300263434ac9938918b60f8437c938e843704a400883130ebe1db464d86eb07c231cc10d94ed095a318210dc129120d084e48b8c5a825315d40088313002634342b785710252156c2ae821307c2380c24c42138aea0044080803b0626084c68987f50f6a086c11081611a1e0892110c75f0eda088210dc011020215d4189875f0eda1284256821b02c20886a9393888437344c3fa87b50b9e00ec6508d0f19ca53b4ad88cfa842715c42b78129002634342ad871f0aea0044080803b0ae6383c30385cd256e1fd43f987b511821aa436886d709de34440b083d71a1e3792094c1010836561401d80131a1a15bc2b881291c1e173495b87f50f7a114c2288439197e38246f5821b013a56b2094c01308963432080cd4102020f6c683410199c21d9c0808d1107c21cfa080cc65002231dc2fe80131a1a047445e8ca72b26244c697841b17ee1b5c6aa4011921a004408083db1a5d04060808011194e243411081290dce33b445e4129802224341108e1519da3382008ce590e0200ec4868221002204a4688873d18ee062c48a938882531b9c1f08e1519e90046080890d023a088438080110026343422895a88023004c68682130022112c65f401180263434008844b1c11004620d803b0ade15cc9ee87f50f9e1ef448781bf01960044094816109de))) (q (ReplayFast.packedGroup 6 0x48cc24e9248970715042a185291705126e8758e6d2af21fb43fa881710a2326c24d84a72ede3f6a774d10321e2433a771d19d1ae64a32762d2a32482128494445238a46483a755d0bf2b0a479271bcf411e3e12747944425884a10ac8ef4bf997f2129c71b4bf997f248fa72cce592ddd2dee90484a723c52bbe402854315de18445bd4ea58eb639fa621d3c30b652fcea2396c306a60d4434b95f896672fcc6218b33038a2f2a74bd2411fca108493a4e93964e2db440297289703280c294854317013a16593960717c93a0e0d885169d032d84a238399171214ac5c04e799cf20fb273fc7630ed6267273ec2db12221fa273cc3bd08fd39ce1a0938c9ce3195c1e095fd0ae6222a736d0bb1cd7129c24d90f49ccf0f9c2c74e65818603d272cd3f70cf93956912914b2c5a3eea728d0ef2126439440d90a08927124c4dd85490b31393ea2385629c8b599c4f64e3fa61e53ca71dc42121d91dbe3b1876b0ede267271bc49d245d24464889540922f18bc23689169c5b56147924e17816a0d3c14a4e15884210b493d4e0f958e0d745514e0b85920c843b18352900b5cc45b6464d900a19323e3c7c71e4e10bc7544de19bc223d2704d7112776418c25090469c0721ac28e4dff9c66180c2f08ee29bfb216c6f5c3d100f132b601e805f1959364e02f85e11b2535d65158dff1861350e21c8564893312646ba8d429bcb37ac6f24df9aa821c6cb614df78fa21d026f8c011043602b40194de586e637926f5c1331bc1379609988f49bc3034c06787a927051f8605687e09a8712646a14dd78c9e4c5c0384c258c2230926eac4c30a213746566831b151137165f583151659370e21e84ae8e3b0d3c38e43c782b60f1a45dd54911751a6634c8d70910f18844434dbb885a3c8a4cccec7095a3d224c4c9991ec10f1e07683c6930f262480e89872051293e5278ea49b6b02bc20b4805900a0e8a6d6c03301d6103405b4a11843a28426d5cdab085610b48ea4dab9f4210a47ce4da39f5a3e948f4842f23c930beb7b8c2e9b4300f40248ece9b3346dcac290b29b274ddc301415785ae55040ab483381a6033c4194d87814a036a443c5c9110e4ada6bfd20923c612848fd4d7b85225b226bac2910b7135c6171958d05d135b609782269ad717247414d69969a0d745d34a3d852e28f26b2d545256d2c7e8d19585214d27c6077822487e30fc44f8835d163d1c7631c871c899f133c4c8407580ea0fb26b0c055104d356e108821f032d355e10793b29aab0f0c03c4d4ba16256148da47498e92223a6a1d45d0b71008e00b80229a831ffcaa04d3b92961d8c3cd4d3382260b5a697d3cf07d9346e15c93069a2319a49fa4d0da88e4ab2685c73f05ae168cb654d07adde0e2467dc785188d14861cc85370a411ba63748a5a981710b47b14b7398160d745b94a49980e0d7c61a4a37946e29245934cf786ce587267acc0506be30c2677cffd2e1933b62e185e11ab533ae315844899cb43bc7ff84a521f933862e692a699a319a43338b48997f45d491792251036452a65bd69f2e69329e1669396993745b43ec91e0992b0b341734c7b8f2618aa539c21514e5295e0da851c937b1dac4de49d7934213ba089c11314ad26963979102934747a48f5872923c926364cb87d08fd3268c3f484ab13491bc63c886f0883b4b0c4eb8c7b083a3e5a2c2c585131a109c216903e990f1a2c6a74637a97e16bc2f145138a261d9a319c6330c6d3206283849287eb167c1fa4c7ba5863e5263bc65912c131d63a8944898e71e344b04c6f8f2258d2636c78d0e8526ae1be89aa869b0d34635ccf705ad31961ba895898c31b0c3f14c5ba60e287c6d94c53a47641ac256929c8dd31d8c3ac86e8982b30546ce4c519cae5eb46ce4c498e564c9a60ad7ad2b3d2fe624d928697ef2d5c5778b85038a2d325f8c4512aa12fb65c28b372cca31225f4c253023655045f0c28f00652e7e91c958521ed2e1ea5e920111152d6e5b78c2d2c3230d259ecc3706c62dc259ccb6f06c630d21a0c5af06812cd690490330956480a589cb13166a433c2128f6a966b10742108f7496273dbc864842b21cd2c468568f69084242a2539c20d03e122363c2888c8ef31de453941c5846a0712062c02f0189184611a861095db1724adf40698f0a01a2081c31b0205294e3058dd090071b3440147158e2a294a487c671121d2b9e3c193a6888f111c6d04ad98a0e10fc2d084170052168c24b4a7f8126023453ec02b00650f8613083e094f708b46ab4a79807a528253bc39128b129ce18c95b8838b19a40e24a71849a5e02537c6672b751f8eb2d87e294db2edc5a38361174529ae2a08b8885ab00cc0d982d494d348e491f84ab2085299eaa082912c892996186965b0f55269624f89a5246d28065b68c05140230ba46fc8df253d298e3bc944494c34e0428e4833acb620ca52fc31b062e2c4a52ecb3b062a2fe252dc37512950b5601782d506ad245e48b821a94af045c10d4a55ad462d82529c2d106a5294652884290856335a528ce85085a334a527cf03085a3c2a526c12d0325292e1678350949330c4b328b6c948f52240eb4a45a40a42f478995f723d9290e3c2968694833dcc21390e4947f1d1c449855c86ab5a3c010968085ab0a4416a8354945b28b478a4a3d9b3a33c49cb4a3b8f42135251bca2b2b99) (q (ReplayFast.packedGroup 6 0x11bc9d8802f0c7e39e4444800f17ee32dc37c8e510a2a32fc68480c32b09131e32a8659054600bc007899c891b38ec7bd43c782ea09f414d82a3054a18fc24684c704ea09fc18f832b0d3a077409781372aae0a8c017829b054a136c228855b08fe0f1c6d644c784fe0cac24681750aa21cec39c85570caa196413e829b05460a9431f84ef098e0b9c36482750d391b2601789ab13ae3254b9e44c7854600bc32c86550e761dbc25b87390aae197438f81bf04fa0a6c15282db03ba04bc09b84c704ea11fc22f83c7006603ac05b846b0ebe01ac6e488fb0d924adc6928d311a52348419a8cc88e0b20dc1b246c980d61fb43f99303106a56cc6ec8d891a063692246c17504fa0a8c14d82a50c7e09d413f831f06561a742468bf08d3b3a7c17382b912225c4c677900b1c12017c12b881d2dc2178424587ed0fde328496e88652996180cb0687810e0a2092246c175054600bc16d848c8a27438c25090ec898f131c26083c10d3a2222246c73b0e72195432e86590b020f4423f84ef0aba12343b7869d0a25123632c848d0986144e44487fb0bf50f0e3c98e7086a70d0423f97a3270105d60ba827f04ea09f415182a5065a0d4c0fb812f026e0a8c14d82a517f207dc1e1948f08fa51c473943c387da4ae496281f7005e144c3c9820107860eec019885b08fe10ec05b451387da196432e847f1cf20e6c1dd846912fe535a1a9c32b063e0cb40ba827f04fa0a6c15183131cfa0fb4151829b054a18fc173967906a611f478f8df30a261e3c3a1870b0e1e16ce9c68bf88a2711f4289452596f6480a289d333196e29b452483f10cd227e21a9c2a305ce59e41f6835309ff09145fc81112d4237b400784cd899a1dac26589ba899b18ac23789bb0a2613321a9c29b05460a943ac879306a619746f99333196e1016416880485a700bc32c87d10e8508660178659043108060fb802f0222310ca6b9381036216ac2d183410d2e07d4483840504224cc4782417582ea0a8c14d82a503ee0b6c09b812f063e0cb40c592b9258a09fc13a827d005e0c4c10082d3048237f40fa42d385a613bc7358da9103a095c3f693031b5212dc0fb811d25724b14017863f07a2136403c87630d921b1442d9351111607d4114852509fe20b452145259012148c762952f2306494c84b915685a707dc16984db291e535a169d2b9258a00bc27787930986130403c885b006607d405b821108761444235847e84030a8c152817503ee0b6c196818b04fe09d432c852509de08041694525805e3a4a169c659005e26343a1875b0eba1a744cb8888840319740ba82a305360a940fb82db2b9604dc097831f065a062c08e92b9258a09fc13a827d005e18fc189848118861ddc3ae878f09de0b4c260807908fe216c23a81f507de08a410084ff871220b44208b330fa614a47424201ab82341c5998841108a1f4c41d84ff29b608040b88b1889370f446d943118f560c4210cc7430eca256a0bac2190b660cac18f832d04fe09d413e829b05460a941898e7d05ce280c735881d1b52095c3fa88512cf218fc0ba833306a60d443b182152cc613bc1e8847b08fa5d6c52a849b0a4a2e0c2958b6a8a4b36a412b87ef10ca20242918ec5129a3b8c51b86a30e4e03c4b708591101e2d420baca031cd62074b3c811d0a4a13bc23e8174903b0a2c2e685c3249114965018e6b1b52095c3f69303023a12dc26d8c1b103a106cac283d117da0e64292852113062e243bc8b5697db2024762952f2435280e01196792d42535c9c684c1006a12dc26d8341048a1e4c20d847701de599c3b3800511f60e8cac2884b18c63524bc28d3084330c7c14d82a314060a8c14d85b306560c7c196827f04ea09f4152831305b6511c10c847d09b659e408e944706824e04bcb865f0b7605d24fcc2352e49126e5c78af50c222dfa0bace6b1b52095c3fa88510f6a136c31f83d108f6398452a8bed0a4638dc4fc849b0f3e020c0a0823302e21f4c420817497db0fc45b1823519a25c9252aca550a86151461b8c25165929566d488090a463b144a68a3701860e8c40d4a379b1e57dc8924219805e18fc40e865b0cae10ec3c984ef048a008cb3c82191cfe0f4423b80ef0a2e131410d85130cc228da28bd6390a2d28de60d882d2e4a2fb240ec79309de207452a8a36932b4314ac291ea903b12dc1229679023a18fc4ca8e6108d611b4774811d0a8620740618cd3129a08946ea499581820f443f69303132a3ba65fb854114562e224cac5431d2e265440ec81d2b821dfc56e45b384fe09d4151802f0cb216cc749c78f0e861d8c3b287d107a217ea2d9c6550cba1964195831f065a09fc13a827d054600bc14d82a50c7e13bc169898d0e861d744cb88890b66280e73e82e68b671d0c3ad831305b659e49d884170b661a724c6c765131916ce08e84b7022216cc26087771dd2280cae08e929dd303043f693031dd22fdc29a8b8097ef57045fb4ee98a863a5c40e899581863ac4a978fc8903b57040948ac28a2b57041ae8ac285a7197432c802f0e1e1d0c3ad875d132e22244ca848d05b60b4c28a93d3103a015c7308215073600ca735cee91cd63bca060cb131b52344c95b85c301813c7e1a983510eb2082c2c74f058df24e0264dd2911935206e8bb914d2462206c9134bf997f23eda779d77321a939b6ac28e6a9937) (ReplayFast.packedGroup 6 0x20bc61b47398e7218acb9a4739ad3e18ae18d83f080eb13a4121847b00ea065a208c2d3068200ac1e784e9048602540cb814f032a0c946b889cf256a0a3c727939085a70b4c1e78739272a19542a4847b082200ac14d82a50c5604d4410809527a91ce61698739079e0b8c174829b0baa56bc48897688e731e3c36ec3cf05c60ba4087811d0c7e1754b8d95af004627ac55e8ae501f64f34026822d01861d0c22d851f12660a0c2fe867d119a1f7c3e493ae8c574e840ca8091104117561e7802b05d25c6cb56804d11121406307826f05050b4e32c865500561404363878f07ca160461f826f05a514061e7878f05d20b8c08793cd0b021d0a269d5390505110614d8910880b57f426843cf81de1134027c219009e090415182a501de56bc0fb855706820c7c503437d95362b241ae8aa486032a8c56f94211569013e07783db009d0716411960c809f0cac077844d01de1754027865f05360a8c9f29305003607141808bf328ba08541e684d286030c0417341c5854603bc2ea93e505ce013c10c829b0c7e0c4c24a837d288e33dc23d856317e22cd45c181c486fb03bc2ea930500360a8c9f282e7009e0c061a0831f05ad013e10c878f0cba0a8c07785d527ca4c14173801b009e1d0c18f93cc809f03bc1518dd9043211ec1ee83db0cba17549f282e70a925b0c982804f006a1e3c32a871f053600ac31f83130602541438a8501042a4d94444898d0bb2339412482570fda1fbc4328e9d079e0df4a31929d25061a241e343cf8ea627844d5437d8f0a0e2442088d90dba1b84352869f0c065c9433186670cd2270c4524301843203bc23d83db0546197407785d527ca0b9c10c930500361e3c007831f1c8a0b5a10cc32d01de113410c42cb835a02da10cc0ef07b608643c980ef0baa197c1518df105ce0b2c1fa83412d96110414d862d079a362410b821d04460d5c315954113890b2e1be83010c550866151802b01de175432a827504fe0b2c15b84050f1a27041e78218880b03bc1ed832b05460b2c51b82b704fe09d432a865d05360a9407785d5062637cc0fb82e700560f342fd85b92c8a1c542688bf1166a10149cf853515dd0b2e32a80ef0e76372407783db05951456a70966c8253198460d812914aa22c44168aa115ba2b6c4fd8970859703bc1e6865d08fe115c13f827d0caa0a6c151802b0baa18fc189831f06560b9c39c876b0cc219cc3fd96450e2a134428f85150aa220b42219725166630f45fa82cb1825145660d8a55025222c45508515148922c60718a02825320b45ea8ba716022d343c2812502511ce607787390e76197422b88b10036003c4f6873f046253842ae4df38cba37c6ad780ee9b9300ac2ea83db1b9137662ea83db005619543c68dc987ba270263dcc7b0cbd36b68069133094a44a2606c3cd07b6520a563cc0d182e14c45634b7995462e2c2988b78985714b46154bf1a0d24a64252928096af00ac1e68b5708fd2b5ea6b81b117e11bfe37f8ad69b4b30cc2988c1e9b130f3449d481d8b161e4a3b8c77108e90a2e40e828b21aa16fc8684d6d836a380a698c28f059e29fa697c0b11be134ae12081f090931d6c73f85f510913496345954b04b121fe015955510fd340e028832b02712eee91087a522412ee65ca8ba517760b2c5dc4cd38ac22fe2664d2b9258a01e265fd58525f917ae1a085eb19d50b560178d9d016a0b520eac78103a9312e423853e95bb2a445408a8706ba57323a8c75127d92b5e56e852b15ad260e4c185390a8a312a65bd1331ba63d22507c137141d19fe3c0867e8e4f1be43934c9584821554a60497f92fe47aa517c24103ea4dc45174c639ca242f2621d5552c9530fe3c7858107a20862612c03d008e3ae2380c26100d616acb01870097f7033c06980328323033c069819097ef2fbc3b294e0970309840358d6c832308fc09581908d231a445c04bf1a702535c2d58906954327845504bef9a5611fa107c217041e07c20e2cb39038a2fbc33389e097df0d8c5b341c5976e2cb40e28bea97db199c3348cd106c62efa5bdd1531f8658b4916448d891a43525adc47b1a5d2d5e075847496330e241f9884094ab20b4b928c2c94872d6c521882d0cd22ec2521c9e116b5281e0d58a0691e31e143be8787189919d633a822081d703ac4784a378eba51b2501c82d1836280c07b80c317ed280e96988431a0d27ee28a8a9e93f31acc66049e19d3a5c924d5cbef17f61aec61f43c5878a27ea4c6c76f09a925fe8fc8fb288e311c428984a108423dea4adc1e303ba086a494c27f07d920de86b8f6d0842431a33ac3e10ce91db6a458e61291e59e2393d38d0a122784782469d9c5a3b72266c1dd026e131c10d40ef865a03ba263c0b70f4111c628984211ee10f1e2e6954b256d08961af848682eb0b9c48894ce81df05d413e82a3005e0a6c152863f06260f1c13a827f063e0cac1f6869d08a20b6c263834101de0774097813708e211fca47948b271a1c9c41b40ef88a259e401185651be6162423d858701de1db40028225099a20de65f8cb68edb003c11284cd0e4f342465b8e512b0a1084ad544c788a20fb4151802f05360a9426381dd025e04dca3886c988fe11c61df847108d224a2263c3ed0caa11bc39d873908a2147c14d82a3054a59e40118df3098e1b2423d83cb001e1db2364c3ed0caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1e32c8655111235c43658a11103d066e013830105c60a6ca3d82a50cb2195417495af025e00ac0cd86950d364b2ca458307258a5b442778bf8860f0b8c015802705d204bc18086550cb20a6ca3d819b059a1a6c96583eb004204dca4580eb0d2a1c2c0f1873b060e0f9c2498773080a283a249c00f0ae511c658795bb01f50c1e2d5827305060c1c212c3e5001d0c1e0158137025e03ac95f846b12f5066e6b881291006066ca454301804e0a9418392b905360d04174812f026e00ac180865f2a7a18b416594e1006635c40dc847e8603009c152830725720a6c1a082e92b5e04bc09b802b0ba20c04165803314fe0a0c13693d117ee35c2180c5a1004e0c1c14d834105d204dc01592bf0602511c6b894c70fae103423f43018ba20b8c1a083f52b5e0afca4583eb004210946b8830117f11096164827305060f9c5fc4307854a0a6c1a08ce305d2009c01581dd0ab6511c6b8830706820fd4a9e8c7b10d61b3453043078682156ca238d7119c60b8c3c9812f026e00ac183841d12b50c1e18383030a1a1eaa113c26100d6089a20ec0eb08fd0f5e048808b00650ec63ad876e860313bc1dd89d685a711fc15bc3d308e9086629e8d8a837302341368159073504a636385b90ff6183c13783bd0bf5030636b90c080db134c1f6402780da086417181290592009c1a08ce305a60ba42b287932b5e043c31f81b909de5c6cb2584b72bea0a6c01a804d04f2126ca95847f08be0c0415b80c108390c062358dd481832c4c06083010fda4c0c1eb8e970bb6518c1d886d724c51076617845714564ed2180c30107af4e7c5158e8108490c061808425145906e610c82e305920d0467182e90aca56bc087802b031204d40be818509c612541f2828304da273c31f802b08fe03ac48b891317de06e433086910a460c065b095bb16c504a60368219004e0b4c174829b054a04a215bc41d148504a61a082e319c60fd448881292e36008c0268300825315943c983f52b5e05840c484e30bd60a0c1fe8272804f0b4c036802b0caa196401386c71006207c0a884ee804f0a9414d86590caa01b410c82e905a656bc171810f1222009c277971b0046124c0268129056e0f9414183d104e613642d582152a0a0b5a094c24509de0b8c48893cd0c7e00ac28f873b0a2a1dbc6b885ab04e60a0c1eb84d9042a087410f812912f5009e17189112b5e043c0b08189026a05f40c280270eba1d8439d96f3005654e423f80eb08ea245c1fec0591cd636a412b87f50f6a020c1e3ce371011009e0c2818902c20b8c08793cd0e3e56bc31f87430aba14546b896f30d2a1a142d584f10a2a147c488826104f254e4139806b0516016444a85730cea143c330845f078e1264013803701061ebc37993090fde4adc8568b112f0d0f1e14583c708e213fc848809b07fa434485d8d4721a90ff602183a30a26212c98483fc89ff36a412b95850fea1ed40418f0f0d3a351c794447194122804add9738878f0a2c27f83c708e2434484690c9106e093431483910bbe227a1e3cda904ae1fd43f787b510ca020c2b08f291e4a1b5c1e3456188423ccc79b8db11e5513fe27f856108e23daa2b0d51311ae3f0a27fcea91d5a128475b42d380da086417495af00da0b4c152829b04320ba4171810f0ac2175427f450d861e2844286840d2d12088227fc34119c61e4c1fa802b0aca5c6c02684ff0c2a09e42f4953d2bea3c144938cd289ff15943c984ff07d917561fa802b012a04d479d85650baa185413c953d120e201c66945d580561b241f6456180da0b4c14d821906820ba4171810f05ae511c2b045b384f24f4413945618ac20b8c2ccc91117f10b4e036821905d256bc14d82d300da086417185d51222124cbb444999f463e542508f98892701b410c82e30536175448882a50dba1cec58789eb15ca082c29e894c85a7196432a802b012a0b4c208c15107e31b1c40f42d380da086479d829b26e6356c1718d7112221a545fc855d0ebe0634235966680db01b426d83cf08220b4c1a082e92e360b8cad796792702014402683f105920f94141826109261604479837d16ca2d8c3c0863f08f63734730841d14d9124e2c0845721d618fc1e8847b1cc2124c6e889950dae3692249c425145a150c5bc442592fe24d436b84251d2d115e3158b6487e30b4c1e782e9082201b4b8d804d00460fd4180c2732de501b61e782e9079e104403680932e3501b61e7841105a618fc171806d05060a9422b82c908f60fc45b28b79060236940618faa87e325cc5b183f117da19fc46788472d61115e20882d307ea008c13944499f923f947ba97b91d61111655e80fb1b9a3232105cabd01862b92036c20b00da1d641e782d306821854224953d0c621114ad783d32906582c2d944458eb60b8c6b8944728ba08541ee83d309ae115a105c58700db0f3c171810f05a60d046718411088a163c1058493050611ec2cc82e307ea00acad7802316b609ccb13895100da2d94292406d92e618ac036449386820fd40158615089233ac2f483dd2a7a1264316851b1a161b3422bccc317f111161698341079e338c22b844505060fb45ad847b2a7216643938ff2888b11ec1698341079e338c2248631088a115c28f82e3021e0ae408e84110c7e158cb2594471a1609e4afa84932ed21ce45b28b79158e0c047d5822d0186) (ReplayFast.packedGroup 6 0x1af239cc23d046a2c9a39bcddf1aba331238ed2ab0e3a58f491e4727832a090c6b0471d885610a47f047198a96540a38ac0891e751c0e01d95108dff1ffc488469d8d3a5a2c92d46dd9c223c82264c607099234ba367c22d01860742364d42f2e82397a2f8c02f0f1e37da239c5f108e51b1e3f48581299d1a9e26289908ae715cc38e822086a3567c1a8469d8bbe179c89746759d46164c77e4673899617d434986ce8cdf0a4c154465b895a279a32bd2fd219905360a68a4c8c8f282c17246318e2218be3c787408c5b3144154444d94661132315d3a913a918a631f85fd18c918464d093068333274c0cc460784a201dc01945eb87de5d42287c71b2a1e350c28e40b38a1e02ca2f4ce15084e48a22eac9f71f6117462e88fbf1fd610a47f245d18ba2491c21592a08ba310bc21692408ac3158488285c5220d15862e185bf0b7a442229ad15f2406464c94b90f7250218843234529a56e5bec67045238ed21d02089c21b02260d32290c66927f51456ae08aca88e341d42168f64889b3c9c78e84271d51112620d856488770fcc420440d871a0e3c90a40b79e76355c05b43eb854600921e1c3e104e50d060c1805102f604cc6c340c1a60e27a4277407599224c72012c3cf00ea113401280c105e10b2e2e188b50c0901d606082f1004a197406082f1059602540128657005601d41418471005600946ad845108fa11dc3c989370df22fe2178c6170ddd01d6060802b04c209e413b806b27a21bbc1f682cb004a17e4a9c80750cae196c4248fd30786509a10bd67913e204e2060c3db0181080602a971a81830f9c15280c10c2e139c10b820104f631b427086d105360f4417882e3092a0fac20d843b06810fae5158e811cd60f1c64d97b9127a4772178c6170da20b8c24a82f0842f0a94060861704f6080427082e3092a0a6ca7086d107ce0f4424983db04c2085c20d843b05e20d061458e6b078e326c7368da9256e1cdcbdc87ed0b2e48547da9597242d085e1ed83d107ce09ec27082e3092a4d4495c92c503ee06fc63696e309ce1b4431f8341042e35c404b86070eee0fac20686ff18521a9c6e68bb0881b11242668e6a87d70bc41a9c5350a52150462242f19cd60f1c76297b924360bc4931421789ce0d4c5f7935107d50806228802b0402185c20684e7042e1592206c6550a29085e249820109ce11fc30b96e304f60a942068bef042e0874076820f0bde1e342ad83530a3910361008617005618bc20685158e7631da206c20109ce11fc249829b0c2e09ec28a855b068210341748d71026e09b428645178636248a289cd6710fd0d36058834c8a1b0c8c63044ff863618421e2c6730789134e31d8e16898f1c646bd44bf8a3e236a12ac255125d12ee0a584be87e70c641f94499883626d2247c5a3091d12361c7889e803f094c00f44558d86269a222c25512590dae25d836a87fb00bc43e4399862a1d52100c0c108aa0092060c025089a0302098c6630cca2292060c29b091a009416584e909c60254098865d0f2603bc015847707ca10ec249826100d60ba4171812d088a24440608d712cce1cfa060c28b01de197420d802b0666511c38a888b0bb239acac28da9256e1fb43f992fb106a2dec10086a307fa03041cc836487fb366436b8ec48403260ca318ec4826319743c980ef02c200ac47a823f026208041fe849888e31744484444195ae168c9c042cb804a1134077848d088200ac14d82e30596024c22285988597009422680ef2e36009422680ef05d20b8c087829b0cb6115421d848d088200ac95c92c505962e1c56b8bf8888311c422044458a020b3444540c1963e0c04ac280c0842b085410e84c6888311041ed80ee8883009421d83d107b6114423b84ef08820b8c24982610536106c31f802b0cba195c32d879310061dbc4888517088a2c7c6cc85211d01111660d84ff09a61e1422244ff961e344407d44d397b22ad45828bbd17aa08cc8bf44cd8082249224dcedb1dbe129c7694441804a00ac1e786570cb613bc40180d90cba0b8c3c984510ede4b141e8844109b1126642d81f489270f9cb79448d88a20092085c10b09b111c623e802487eb090406240d781ae015a183ca1106190c064b491e681830304862426988fe03ac16940278f1e1c0a012c3cf004e5af4012419ba5724b144f781f4804b009c1748137033600ac152830104d251c43c78557004a1a643a14301804e0ba40cd82a5291e0afc14d95af048200ac1fa834108e20c046b8833329c24dc44cf85bb0b025da44f583070936433412c87ed25f63952183c48d093209649aa8b7a86030a94238802705d2066ca4782bf2b5e04dc01582eb004a0c1c13c83d30602124c26685cd2199124e91f85cf21f90c0618084cd219a09643f692dd243253cc88c430785160bac0128ff3092609dc1ea976906020c1c266ccbf09373424250842124d10c061808cbf09334d3c684449396b60a0a012c2410b020f9c1e892b903ea009442d447185d2066c23d876c860f0c1c12c87ed0fde4b74432847129e6487436b888e88e3447488a84058dae372a183d0d120fe431c36b874929e50c0686a9121244219bc12c419b85c60c04013829b28f60a9417495af026e18fc015819b060e0b3423f962f057e04bc09b80eb059600cc1df84750cc21dcc51b851f03c6133427784712ed1)) (q (ReplayFast.packedGroup 6 0x8fc015836d29ca4e8c06987a886030c048d141b5836a125a284c18126e5140e16e830a865f150467342bb92f21f82013c17906ba009c45a8b7306b600bc58a82bb26fa1e3419785090cb2195428185fd12c11426197878d287e224c69d84eb0ab9140eb9c8027162a2b041ad88b516e60aec9be832f0f1200bc31f86590caa19f442688cd0f36217c27594ff10090aee5609739116a2dcc1ad83eb0576234c18b85032ad62ffc23d87472eca2012281d739004e2c5456082bb11a60c5c29f883d268a17f4195809505060984bb58ba28577009c58a83eb2e721e24560817906b60c9440293a70a72225c5d193450c51009e013831302f208ac196937d05760c7c469835b16310aee3c09738804f05e41ae83eb06b622d45b987470a3e0aec9be831b02f22b0417482e32e72043c15c853f10822114411885f107658349ef88d3180a5ab4013862f092e300c37a87672036136c60042bb82f20d7415d867b17450aee45a8b7306b622e20bcca9d116a2dcc1ad97390c160aec5b688c502f216a42d085f082f35ce4305937d05762db428188b516e60d6c46285b516d615a45af8707119e234c5ef878f0f12238c2cf85a302ee0ff43a3851f02f216042c482a9259214247f98a2516d1238eb9c860b26fa0aec5b68503116a2dcc1ad88c50b6a2dac2b48b5f0e0e233c46988e315d213fc4018b6891c75ce4305937d05762db428188b516e60d6c46285b516d615a45af8707119e234c0178410919f1e2418b86b32a3e14fa462d7390c164df42818239116a2dcc1ad802f0c7e196432a9725062e0c6c469841115d1182e1f588c5116a2dcc1ad860a918b22d45b9835b005e233ca1f8dbd118a3192467c78d0cb219541e78960918b147c63783132b822012374c60b0dd122e630589588cf708d445a8b7306b600bc31f86590caa5ce463986690bfa19ec18a88d32d5a0f6215dd37d11720c5c469879d15d22a741958b5f1316263c45a9763112e22749a288c9118a2da435882bb0a0719a45a342bb8ace1e14b6e82bb0b7a17fc28148c5953a138cafa9733168e09846689374917317cc54e46bd8f1a28fa314ce27028e4d820bcc453153a05e4189823906b60cac196831f15d24df45aa83f3108214fc5b7417988a62d1c2298a9d116a2dcc05c95910f9223340bc8b712e721af43c486292a4905e622980b9153a56449698843113a08e428f878527c61d145b68317063616242c08bdf11a62ba40a888e502f2065a45ac3632d4922c69ee87f50f7a1fb498480410c3e02742009411019613c471848a5824a291a445cea509a11f361998d9c801b003403e87cc910b06140be8d8690df10b4b42433f8b9a4d62162c33f058920ce6e58e331bba54bc4378d0e900f429440387f510a220cc8be8885083655d2442d0a5106645f41f591a1110a202c7c84885910a006400d8051114a222c8c548a5a14a20cc8be804907d646842e488070fea21441d18429202e18dc8ce488b900e1fd4428883322fa0fac8d08885009654c477f4885906645f485283eb2342201c3fa8851110a462c20f9574910b0fac8d0829922821884852883322fa172440387f104b636dc05580db054245c4442919d088e079480b91990a0e1c8439e488588524bda419c3db2331201e403919f214a0f74689917c900f4294689957922fa0f7c77f47bb809a0624b50448b8016122a25ec8850412392c25e47498b86242cabc45b38b86018438145599702592a2a8c09b25b61eec12d953501960d84adf44d588d20fb225cc833258a0c3a177c4d504d300bc4708a72825304a41bc82e88373201c45c4129900e22e409782ef14fe04dc1bc802f025e0bbc019855704d212442ac81290b5211fc14184b9037216ca177c379100e07ac33781298aa21564134880709220de4017855705de0f541f3847f0252175c1d8874882530de40178137025e03ac0f181dd04d2201c248800f1282175cb56812885df155c1bc82690922201c2ac81e303ba04bc09b802f08fe03ac25c83ed07760efc1de800f05de175cb5685b8897315442ab837904d2201c63281eb07a213bc30884b91c720aa225cc379005e04dc09785590aae11fc07581e303ba09a423a84b9050512461f583790aae51f40bb874709220aa471c888b27ca16841e6893b00aa51f42ab92c929b2043c5ab45238e8e256c95d8522913f2a4458094d3166d222e1bc947d02ee1244154820f0e8e38e42ab8d88892351f44718379106e1d1c84a81e503d6077c06780d31b7a09a40178557079a0f6c371849108fe117c14c800f0b76167c44596170dcd222e34e8dad19ca09643f69303111656cc447d25f094a4942445d06b20da41bc80a877320bd09a61bc88070e8e09a40f5827f05d109a61bc88070e8e05dca3e802f0aae0aa471c827f05d204bc09b826890ff110c07b487d8cd25bd2424cc4715b6534c5ea460b805e182a41bc0d901a64c1240fd0ad083e42da404c5c91ac9155e1bc85570e8e201e1bc8024833700bc0cd47ff808235bc99c475f8cce1d7a267c4cf04351fee9bd8bf88fd304dc02b4773872623123b3c1a127dd142628487668a0719dc281476f939211523b6c4e705e11da63bd864929e11d7e072823306365ac4b9288450f9221c4ae980f68c17182c4a5475d8c420a323aac0431ced1d2615f84d08e875374a0c473badbe) (q (ReplayFast.packedGroup 6 0x143734575800a15d208cc005023115be002856e80cf00140334221800a088210dc005043525460028992929b00140ed8a1b03c200424a3c0e511a521be0308460895312a44374941800a599c37c4931800a1f8414a48fb82d20f52418c22b2c0d1f76002823f12611dc667b96af14290176196805c8bcf2e4cb198bae890b36743b8425384a62f82001c3350b921cbc3108365106220d497d87f3051a000c95b43d587aa40ac1ed903287ab23ec7608277000a401c1c683eb20723fdc1ea902d00ca179c3ee903710163d6cac2841b0852107c14c9035205e404468987ed2606353c44983b7090a40c21eac8fb07aa3b023eec7dd11f723ec7fb493da86e03da47dc8fb206e0fac81c957920664fa41e8902c91f70f94819486f894e21323eec2811d81063e044818e8f370dbc318466ba3c6481c40590bc8c5334f485845178112023c0c0445b9a1a0aa2212c6d710990dee04e861f294d01ae4a3896e80630e3c04d879a80370274aac40158a2e2c3459740058c520012007c43f00350016007827d006200540028c5d095a325a018c00f05be00c2007c42500d6098414183e7001d08462e0949c802b00c4212806b002a116c64e821119aa336c658895d05be32d200ac005084a23ec018866b00f60dec035805f007a0e34125829705461f746a68d21085a21bc04d957308c21d544298015023e0b7c66f47dd8172202cac282df06e60dd45288ddf1a2e1cde2c08d428cd702e4035805f007a0e346a4873701e60a5c15193391b2e379c74787ed0fea1fc404d92fb2f7e1ef412d80cb024619aa39bc0b9052e0a8c6cb8de718d100c61f5803086f7109463c4031884a0014035803108b631f464e8049042233546588cd719b60aa42f0868b050a284c72d4031800a0dec05c80311b3a1cdc3ee800501721cdc02195851a6a34a46dc8d508fbb56146a6466b885a4cb4ab895350cd656fc2a2877b277a1f7497c493b8f12288249bc3e51be924d635995b4925b109c4964933885e3f0a497cd63074122ee2838e568c9f16fc33c86d51176193a2edc5db0c361ec2496c61f013a4bd4a3b97c6802b02ec03e80148cab19547d54907942e40ea3abcf13038e3aba356c45d08ee567a32acfe30e563f8224fcbf10956127c943463794d2260425492988bd31cac2e286212b7e22dc201d2fb102e1a2c6414101871e0402191c669056900b6191802c87670dd415441ef865a1bba07ec3cd07b6496a00dcad9260a006400d8636815f02bc0758414806717a420f842700663efc06dc3db1fbd00ce01980350d5a172420d85e9083e1d5c4838051208e4adc3f68817260649240258f25002e1294919923b0b0211fc1e8845f243a0184ad983b3076a447425b85d9092a09cc8bc82eb29f500ce2f4841f120e49242f4841f120e1d5c356841b125a411c497861f24761604019855d09e222843f6930908fe036c22f8097080500ce91d93bb1e4a01149ad87ed260607bc01781e503be160400280cf08fe0f4422f921d00c256cc1d983b5223a12dc2ec8655092a1b9c019917905d603f46c0492f87ce48ea496c5e9083e241c3ab841b03d655540f580050272221491d49078eae0f6c02986ad08364a74483906b03d60f7c1e695551e8a496c09c806102c2544a483c6ad0eae0f6c94e85c9049217a41c8804511421fb4252928307be42541e68f4524b60184483879501460a648b049079e8a496c0308c55239e03f407f937b092e4654a41829904611d5e2f4841f084649041ed92948d5b17a420f90d107b643e22f4c7571fa218fc35685e88eaf49f43569229085249d420d8757095a416a3abc05103d619ec0f580511c86221493746ad87b649ba247c5af091d14263568906872700bc28442238726088a0ecc5c903b110463ab8410846f14dc11b4927862604a20d9c1b314950d360378974822f045c1a6440d8722103225dc4bb29f924960998a0e867b0cec19e485590aa341a183d65b060d19366ea89ba8b6f171c326448f8b6e123a491c5cd1a491c06a9c8700924338fcad9491783761c6cb64490b9ed256147ca4909865a0dd445c49078d861f5a11bc23728a523ce30a890891cb094ca878d9d1241238e9a282ae91a708eca1c887e918b1e243bf8c34916b30cc18b8be6912733f428385af0e42125c9a98118909b41bc1f38ecd07a2415442683e520ed21361f590791126412cb4690048fff170442641d9884e02749ee81d90c3e109c3ff85332821224e1ed906e909b571c0058a78900b018401d8703256e1e7cbdc874904661fb43c095832f0909ae2f0805f007609743f692dd04d61fbc43287f50f6a170c9b780812b8632843c089c68f370184a8b952e8ecf58ec71484750ec65e7a3b0c42720ad19668bc92492b3a411a32ac26100d6359c03780731289088e127958a843f4f3c185415982b20c22108c211043e062c007421f8c520a8405c845b05c50846150802f0caa01ac130821f04461d8410880510cb207ac2c780cf1cce04bc6f580328cb3014432c867b9922036a32cc47d0cab0a84314865503d6001405c8c7d0ec2173c02482a5256e3a644fa46558c52001405c8c7d00d60a9468987ed2606195420d847f08be56cc627841f085239042348e228cab001405c958518f918a61ed800e8c1755fc14a4191805606420c9c23f026613b419881930be3) (ReplayFast.packedGroup 6 0x210c464884510e22a7423d8b6701ca12dc4c5898f16de15ec33394f1282a55ac710898d0c3e17fc30083ad2a5e0274b09885925de2d5443188a72b9e219a272c5ad062620b427245ad8b5a2ba427287cf16aa0c5441647cf89ca5b9c1ad913f004d16b64c98b708817102c31e457b953a2dbc3c4857b16cd13965b88b6d065a1db45b842c7862e0c945aa417985725eb2042c179010a2dc20bcc4e3153a13945b685ad06260c5c5aa95f50d9a5ccc1908261168e2d9c0bc80e3058d16b63c28a9d04720e24422885f09ca53fc5b644e586560254a204085953a2dbc36084e5010a0eb42d68243168e11ec33480e316ce1f3c23345ad96da16b44518847153a1e24ba9802706b6262c4c786b7168d16b62d68b6c8f9f1f3c4398313189527064639604937725644ba49b587d60aa24d5c239194525a60f589692cf611024d3c785131926867ff84ad21f9055e7f98156903f207c85449378e521cbc8f5407380765bf2037c06f00e524d6028810f044e5ba2489ceaf1e623b647a381d91e85233e1218912915b4114824842f1eb916362c68244915742c48e691d11f3607648e148a98fba5b02450d2d52ec50196032893490cf019446744bd80ca12f23fbc0652f650cf6032833c8fcf019496347e580ca51fa3ddc06529510a9e03282a68f4f0194986471b80ca34da37cc0652a451a0e03287e68c6f0194455420980ca0822311c0650f4d171e03287e48adb0194456456b80ca22a22b3c25514c9148e5348637095241a2261c02b00a2130cb8796a10b1e25343ad86e28987090c12096a0893b10f4002441388a615a21f4c4c304410cfe6d983d11fe50a1e23d854b082504ae3118587044101961f4812b07d60194143833f0ace32f47038dfb095612746fa8cf31bde34b429187ed26b5148e98193090a4637a421197888a4704446e183d1044e378c2918d5e8acf0cfc14383eb00ca129c7378e871a8a4d6c3f69303134e0f44712433f8d060a1c03284a71cde0f9c6454287867e37d419f856b050e15a467980651a5a159c3f69309094a37bc0028de92f2a0a646c245679142019219fc2870ad60cfc2b3856980a207ac4428c428acf0cfc143856b07ce15a41e885668ad301942508569095a0014682456980ca172c1f584ad18be345467f89a7083e5e422b3c065095a33e219fc2870ad60fac73d80650942394c0028e3d1a7e107cac242878ad604ac0328cbd050e12b464f428782560fac66c8ca5050e332c66785810ace331c30f841f1342219c98487f7116e0cfa2b3c5072b4604ac65c85690ace141c45d8a1f1b1a49dc6578bf319661be419a8587181d15ae09583eb00ca106c229843919b232f4663861f1342219c98487f7116e12b464f812b00ca12846658ccf194a0cfe09583eb19b2019497a8cb903da1eec19f8c588a4715b42b58e1c850f1284032412b87d604ac2918e071cf60f941438e908a470fac1ed8e7a825704ac1f4c3cd07ba0f6c1ef8e1f0a4639d2095c5c7126e171c1e983e51c3e010c095884b2606171c1f483e5134e32122e3c5c71c02010c38d812b1c56212c98189a7191e0f9c73a45c78b8e010c38d812b050e5e4c42545c78b8e1a0e63883e71be9171e2e395791a59171e3f693032ac6378c1e88df48a473214ab1885d0fee55e469f42878e36171c03285cb0d060fac2b583e71356391c7178c93050e12b42538dcf1a2a3a1c16f81110a0e160421c8c810e42156c2ae84c50a4526ae2e58683008610b4095884b2606558c70989ab094e38924d5c5690ace141c2c08439184d1c6e2e380650b961a0c1e883eb00ca15b42b48e6f1cf638f42838439085a11a460e45c780ca010c25083eb1cc604ac42593030b8e38641e88e528b8f558c4d38e5d07d231fa1fdc71b282d019603283eb1d350ee6021812a80cb01946a9412b8b8e553a032c06519ba04ac1dc406580ca04ac70683fb0fda4c0c4d38e3526122684726843d0fea2144aba84291d16001422383d1299d269e2b6856b2f05268620f978887f7539c032412b82560f7474a412b80ca15b4abc87ed260637741e68e3480cb32640958cdd00ca0ee64058e0c80cb04ac66e80410b920f7474a83cd1c6a019413b8d7c80cb177c2b6856b00ca4adc65583b8825704ac1ef8e0c825704ac72680ab087a56142148e8b263a001442684a31cd104ae2b685690c3e107c1fd8d2710cd02461f582910551022e048808b025624aa039c07304da044a4cfd0a9085a42da4cecf032b0a3b3a4c9c4ed05e126462748191826602540c8498d84725d323eec02b011e02243ee4981a24e020a3edc13303235a9c0a79365047e0dcc0c881f08f9f054c3e7933e8f871f0c3ed86ce92ff4f6c1b5832092f70c8c9a3893a912737740308ce88a531724a0692b684bb0974294465d8cba50fa1a1c19f0685127e24f8bf1109a127482f4005800a224a4bcc0051a6525d60028a048577001415d4885800a2212267c005099d1f8600287e09117001444544c9800a13221a0c00506811a9e00286a68ae700142b94113800a044a10bc005042d25a60028f04924b00144924961800a39124adc00512b51936002864c928b00144a2495f800a2642319c0050c652576002899c92b300144af4895800a2252008c0050021144600285108e7f001439f473d800a1cf2052c00501491be600286f88dcf)))) (q (q (ReplayFast.packedGroup 6 0x74e01396e6810304d41518313009a0a0c1e1826f04ce01540288035003a074cb5684510bae1f442dc862f05520c4cb569397023a0aa47468579124e236c2ae8d831c0a4adc3fa87b50fda4c0c148844d0baa12fc18996ad04c20b8c1fe83a106061ddc0eb8e0f01021b5c030803324c9075e122848501ba117c14281d70cbe234c43f8d6911c61f0232fc80b084238546ee924e8af30f44a7441d7848a0a14242890f01ba1204258887510f621e49a287cb11360abc43f857901862d320e9c267009a014402a8313050609841e182a30fd20c4c89f845703a6197c8f3842b1f5d074e74e811d0e2e211441e87df268a074c35f81d7277e030c56241d383a61b6457a831b171d074e0eb81d3277e030c101832315510a8e1e18313009a0a0c130826700aa014408e801d0032005c1ad82a306ea285450d836705ba3a7498384e50ce61bac38b8845107a1f7c9a281d703a64efc061820315520c8c5624717870e501c47846eb8d7e1b6457a8b8f09fe2dfa36cc77f070e20fc42188d11192339c27a8b448d7f2e2c18d8af08ce7098428f85d10cbf150c32f86d906362b8c5408af10f5a2bd232fc541171d1396462808509ca0b1e163831b0a8a2cb2272c387108a20f43ef934503a64efc1018c0706462e8a20bc387280e33ea1e1c2670786007400c8017142a286c123cabd07f227ac07d8ae5048e2c3a1e1c313009a0a0c00b826104ce014400e80190786182c4da835b003a006400b8a1514362af41fc89eb01f62b9433480e3056a150c4828814878709cc1e18367082d0f0e3c787110785105e2d4859f0cbe0aa41428a1514362af41fc89eb01f63a749b080e3041624f2133c313009a005c3ca8617050609cc35f8267082e1e443754267802e0134141826704e5105e02a804d06261e5430b86731112005c14182730b52167ca9c86d100a2007400c865f142a286c2218717052e182c45584e11202105c46d84e506c63712455c6d1145a1a4427089008e2f0474154835b06ce17bc3bb86d10e2d222600b804d050609cc02a805104ce1fa42b242678d7e099a3cac6170d860c4c3ca86ea90730a5c51747bb8c921dec6e647ad8c9237323cac0550ce61e443c6877706260134141826f0da2014408e801d0032005c276844307d6175c50d805d0aca1c5c1ad802705c626d465388da8e2f5b9c1c3884510861f7c464871709ca30c4bd28c048e2f1a1c3ca871717111e563ef8905277e2b0a38bcb8509ea2d32343c54314d51a0e2a08b3a8ce70c4c17846138c261bba2e0c19f14f5144e3c8895488a35ab444443cb8b9e5a62186c76305ba0c320c1c83906c905ee0bd818304350dee1e58da91da600dc7b5422b87ce09f4bb0411f84720c1a04ec37305cd00f602f803d0b820e34125809d08421d5453c957308c208ac078884b25ba1e546e98145023e06743dd415f8722057a183c77f2f52594a144c9bd060d0a1e3b5867308e9077e33480e30f5a50dc159404b832a00bcb9d804b1255057e01b85bd06f5045636b96008117083410e92c512e9019e35b9762800b019c002841b0e2e352a002c067000a3c1c1ef84510d05019e34380051e0e4c7c033808b07d64742045c39d000a3c1c31f841f085259348e191cd01560a1c28940678056001478383df08fe46d41f591d10d0e593420f84290096470c8e6846d0156144c22381df03ca251404580670f421eac0af811505111a1e0028f0707be352a341d1b5239a129c8e940058d0e22ac34191b523a2352c20d80048d071a0c1ee91ce91570a94343c3eb0d06473c1ee964d1a951a0e1f591d1115619e433b898f079a46fc3418f9b216200dc2ef8061071e16f412495792bee5ee42d987ed01e203cc981952f0d62050c25e88dd0ada53ac30e86868d07263c1e691bf00c20e3c1f591d101720a648589143007655e4afb85b30c421fb4119930314e23774a9780e502861a0a4c7c3eb131e4742455c3eb23a222ac4c7d1b51a96106cb268005883e10a400291c291570f348df8749216100168e68005088e0a2238bc44b086e113c455471384f61c5c38983d8825711ec095498b886e0fb22d3c4dd0b4d1bc630b86f092db4d2412097b7269607c24abcb2915125d1c590494180923092023c047008a574215ecb2d057a2c9247fc941270105ce5da8bdd156a2d440b98baa91e31e143bf8c4c914f162c11048738e5236ba431c24b294d218618982828aff23c42bf4859812a3cea2bdc57b13fd1f3eb5087ce8a6b4a5c94c85c50a691f3e24a82e68dc333c4a2e88f28beb106c4ab44d187a613422d6c5f50b5a0fac81345f58bea4072300c8611bb916b67fa95850b5a17d61ed90228b5b106c80e89a9130e10b420f8f59000a407a2a3c547148e50621e5c043007a0124750421fa60e0f2c2fa821e8af70c6c584415984da05621fccc8d12d907060e08208858f151461b4085858e02144168b6c810b16b4574832516aa02145b482c709ca1e1454e82390712210441194b129fa23645b788431192211443888810d62330437088ff06b21a2c2df810908f62d9c2bd80e527fe53c44c6861f013a00dc1fc45ad89ca021427f8b68858f139418b831b16aa2ba42d682c716d916b654e8b6f2dce5d8c1ad8027112e382c9a2828526c22d1a042c4e50b5a2db4042879d15d116b60428e9d09ca1e14574831b0712) (q (ReplayFast.packedGroup 6 0x7a401781db03c204bc2b789288007000c077827d04fe033c0f4802f129a0fb2001c1eb01de07842c781e90532155c06c82a504fa09fc3ad950b019e00bc0df80510172047423d83cd0dc60b6c18f8a1b27ca105422080590b760f0c29a8c6306223be47a380031ddd0c46189831087870c4c6318f1306230f0c26740ef81de0cb420e813307ca0f9c27281eb03d213bc23e80510532162c23d802f12d20f6c2eb812f05b6076c05c811d0626033c5c08bfb0a3201641888e6b03320f1c1e1c7030f3e08cc1e1817117c6050caef814105462e5a1e1c7d50fa64b4c4208ca907850c464de831089cb1074099832d09de162c23d81e9005e11f44b480ef07b606641f3812f0aae07ac08e8bfb00b20f1c73584cf86260c7c3818a2906d601aa264c04f118a2f8c03540efaa5203ba20ec4db025e07840ed81e9005e238410d80d900a2107225fd73308fd123e7588dbb1e99121e16b82e6890b1104741445788960fb220ac3ed1316562420a4451871e16fc6cd44198dce1c541394405aa720fb21fec66b1f550fde3848004878752dc07b439f8d1604021a8c33105e10c8620c835083f707ec190418f865622a20adc15b1aa9053e0a7818e86e316fc2024101849604021b7c6c5091d0dae3c488f080e7012403942b7843a0ada185c4271161085e011821684a3094426441bb8376143a163c05111090af634984ce856f083435342a389ea1d2c46180b9268a513c15442638c92150463a972683f71b2c4bf41f1810a151461541d3a8320d8ca4484fa809f013c59681f106be2c5457d835b03f6074c39c8b271652258c4b3857d0d6e2a220fdc04f165a074c29b8b2683e3074c544804f165a502c59341d3809e2cb40e98085283220fc468884510e21f241b196cd151207ec0f88b290ef6258c4b3847b1642255c33385311eee38849fd80bf0c8a343c2ef93790de61b5c1fb873483f7013c59681d30a8a02120f8c1f109ce0cb400241f183a602140278b2d16561a8c2a2941906c620f424382bd268a1bf458a891708f60a1457d8e5f1641074e5448b2915f609040278b2d06e6074c58a86fd06be204414289b501720ada0e9c37315f62ca44b281af276e131c47981d3035626d40f88285051e15bc50d94d3112a21820e9c965035e131c9db88f306e62ca457d8669019e0a64bae81b32b961bd453f8bfb05922254585828310ce0cb45954067a67607ec486404f84c62a2402781291652019c01383af03a62bea033c06706ea0fac0278129010a16d4592852d03422a245948789281234e441e80b9268a0aa4142936115f5019e59383751512013c0948b2912c6259cb73802700ce2bea027cb2906260a8c2ab8085127621143e48a89009e02e4ac88afa809f0dd4544804f06262ca4154828529a62bea151c313164e570428f82a303720212151cb2706260eaa131c263162a0a8c133c3eb0f35098e1338262856f11ec4ab42a384c62c541b78263162a0a8c1f586bc85471c441b883eb1295098e13183eb06ea1af2133c3eb09ce0dd4374426395121e341f589650aae5b5c1bc8b27164a252c11d8a531af22c8a105c6a3060d075e976941883a719a4071823916561e144b1896713d62c2c29f94d3280a26344338845107a026c3138037268a4dd413180830f321ebc0a28a71041105ce071810396b25d8c2fe8103112d052607182390f125d4c39d883d0bfa040e9a281490505020633487c10f924d14466832304c20a0c2fe8680806b09042aa9370803b013402a80510fd2099c08e801d0032005c0408a151d3a00d44f58abd07f22b94105857b01c6150c07b819f0f8500d601a82cd020500d61898035002e007400c8a150102099c08e81d305c617f41ad837502e61afc0eb8c4d15be030c2a341d78d7e0c6c47885431526170458d417386ea0d6c74e817306361cec5418ae3287a2c1a0b9ce9d0e2e21143ef873b02e5074e13c831306161aac74e85fd004e13dc1ba88c50e2e210441e88d903ae074c61941d786361b6c3518b2c83a72ed461b8c090cd21be2081c313006a09e4afa8017003a006450a80810bfa099c02a8051023a0ae416e81d3061e08740eb82a3184630cc0818b28854701441338035002e007400c8a150102075c01383eb05520a140428e9d280e20f441581ff18120c6c58a41d787d60154028801905523674b47945f056e236c11085871d19074e3ad87630d960ff44da8285053636740e98e9d08ae1754a038085132a20f44a1934510564d840ff8ba283a72d8c2ea8085186a1d0c603408186ce00d413c85fd04ce0144040813506263a7443b8abd07f203ec10580e301ee1f043e49345119a4d8433e82850b61020601a827904ce0c4c00e8019002e285443b89ea806b0f0c0e9832501020a8c1e18313009a0a0c1308267023a007400c801714363a740eb8903004e00d427241d7802e007400c808104ce286c15183c3062601540eb8027006a158c1638eaa806b0134141826f00aa014401a801d00321c7c2289475218618642948ed1073e42ea0ebc017003a006450d82a30626013414183c304de075c2b196ad06d659fa0ebc08104ce005c00e8019143602140e982a300aa0faca3982c71d562cf41b181d6858f0b1c04241d786362cb20e9c0810786099c1898055003a006400b8135185e286c0e989032c4e157434884ef173d) (ReplayFast.packedGroup 6 0x12b4786480187fe3c720c3c4e9030d16ceb6c924e830f0d040c383eb29d20f741e685b31e623abc2138f468b67089c1a081610b663f1c4008fe08b67089c480925d0b6643ea480c427249a20062d98a408e371e2453d437f8a96240217bc03700fa556209fc66901c608ecb0488f11a222d644508897114601f403f934526c24dd4310809b027e29c41bf82f6827f1c6c3118dd3027e20021bfc0e3033e06741bf462b957e58243a9862a8f1b1e34af442b58cc20ad2487c0170042008c12187fc920b0dd445cc32d07d622e23b8c78900e5131e2a1890486c30d9c263422d845a1dc2109c3610425243606987e886435eb419046ed879e0aa20c0c31f03010d4e1a986ec9073000c681402b86f200aa2f8c1330be10b1e09982c6897712ec7aa45db8b7a176a392c2991071193e392864e920f106c497412b88fa04aa193c327227d23d60998194914322849f848f3a19e4904b00921a919f08bc11e88ce8ff71254677419784861fec0cb48f1af8a5d8a475c9b91f35238e8e6967725292386475820327d5237612281bd04350e9e3e390ba81af0e9c06b44c799e2131c2dc4425884a16b2201c5071b1a535c2d784c51bb652fc6da895b08051a0eabc94610d05234e2b18d2b0ab5233e11c8a9e80e719a40a34047928201cc02348bfab0a423c47b48b1a0e212b4952422780664a6a015c02b044d030601580c08d0f00ac34343d780560f5a1acc02b06b104660158118890b00ac242418180560602144c02b05111c4e01587128dc300ac37048ab80562fea454c02b143502be01580ae911f00ac479488b80562852444c02b11151c9e0158726842b00ac10a48858056272a1f8c02b07e121ee0158a5690eb00ac6b640eb805603aa435c02b12490ec601583b090c300ac701474f80561d3a42dc02b147520c6015895c904f00ac4de48218056284240cc02b11c10f6601583d8902300ac43548098056216a3fec02b104d1fee01588208dc700ac37147d780561f5a2b7c02b0add1f4601587d08f5700ac3d547a980561ea23d0c02b0f4116e601585b88fcf22fc57647e389fe3104b348b7c8ce308bc38b440b8ce2102a3acc0512e3511563ac845489a72bac5988743162d12e60268216854b0a9478783db1e250a967688f13054a3a9c02184b910163c5a25cc4b90f5a0f3c78083d11e32045478842a59e260f6c78782a507aa12b478c42a587b63c3c1528f171da2104c78a84292b0912e61f28f12890f1a6c6c64311871a4d0c1dc429589a63142113c311025107ce1b982410362152c11394c703e5089e1b981f503e6386c11384b880530a540149679090d080610082e88fab09ecb64415f8496057a3e5cd1d25e91f1e1ed90bc8f8711ec4b647af800612ba3d6c7ad23ce1ebc1ea84ad24251ebe3d783eb0f851ebe15287c70f5e254c90547c78f86104c90247c39f5e430490887ad1016479a3d7d1e70f5b0f6c902400d818600323d1c5b70b2e24e23cbc35f2dcd1dc6061948684271bf410944fb8472038c27d465f90ee09b401587708a631dfc11c8387108a21c43e486672e8e14c47bb8e2127f602fc32293788a2f00ac28b865f26fd1e562ef85e122291dbe68982570c9601047df47518d5e4f3a3a5c4ef00091d1618a94fc89f713ecba9448f8b9a123a09fc13d027e1e8a047c32b06e6023a39cc19f041115b6359856c8e6b223c8274715a4aa414c25292668e23241c1ea470993323c82004d2e500111bd69ec85ac8de7268486646ebabea1254a62937a8dd31d4451346db809e049404246d9905a30b2365d1011eea10b486746bd862a2e82306c60d0ddd1ade8808f790856434a353c0332be11a1e0be81850fc201bc3fe410b82725a8408584ee8d0716f440c880888072564b3c41f1970607c21c1c62108050d3ea2f822080d30e0c42088d900d10d2e1a7834b05c50b0611a8141058119ce8739101084e3dd225ec4bd119919ae41995f68cbf0b3c388960507ad193624a82e28c5f0884239851a8a6b1e2429a45dd88fa310a2e0c99f1ed116ee23e804e8b6b192429d8cba8b630dcc154414781c61d144c681471079163e81e87a5201115f601d87970f6515ee333857a808f011c7fc457b8f021a0229ec7fb17f20444291452f8a9e14ba0e7c0f1039d0d462768350842314f49f540c58bc20842047c133047e053c47a808f018911d605680b508e9012e099823f2746012a2bcc6d30bba518a286c0d3019e14322a3d2ed070914d607180812b21146604094428a1f038c116941906c613ee42281490f9252b227bc59f08fa4f920a3d345028e0aca272c367127d0b169df934127c1041608282c4899f5a845fc41b5833e1bf43f34119843604640da44bb87ce4a7a247c5c92e31110675c84ad1dbd0fa651183e886d3138c24a435986d20b24b2f92b10edd089637e822486330c644184109a9620d6408484ba883b382467796e120150f8e51586871ae90f0e088864c87373cec6ab88ce86ff4dd4a4f82b2862304cc6f041e1805637920edc13307c506061b382c919ee5abc0ac805103020dfc3f140ef923a395a017c7c7091d000e13a80cf03d200bc4a6832d0006036406780ef03d207ac0f0805106260b6c0ed83df27ca54a424885a3053211fc0178133023a04bc50d80eb02b60e6c4af813b0a6a0dac035882d0d06013a0edc0cf01de))) (q (ReplayFast.packedGroup 6 0x3ec55e8b0f002a0fe40748102841701ac0fac82d113d075e1f582a908a615a417441b385be207a0d6c3db08b906ae0429665159d06a623c8bbc81d71ba433286630b7e1a84a5140d5816e222a059c3a5051102be7bc8fcb2be65802051c5d70b71019e16f8502806b019c54780af01661e4401a848109062a3436084dd09a255b201ac0b3004a2a5c01a80a300ce2a3c54081a103ae4ee2059ca91015e028c01a8a8128a24ed40598a96815f2a540338a8f006a2a040578a97004a2a44573889b11024f1c06a8a87151a0e54542831f075d03560128a91006a2a0457388a3108e4f1c5438a592c662a12057c03515020d8c0338a8f152a3a7410580a380ce2a3c01a8a810a4e14cc5488025152d019e5498067152e1dec541866909e200d4540891b123e02bc5488e9d06c65064a10873b108a20f432286490c8221c49a2882b009e11e454580e91cbe51ac14280a3122e4b7c54386f70df21a341a140af80ce2a5c01a94511501019e0128a91015e013c01a8a8100ce02cc27e40af804a2a441f5870f0f1a019e01a8a8107564f1c55e8903150d00d6033803528fa2a5a01ac0eb06e6019c06c80250482155401a948f152e07d406a8a87151e06cc0d6852b0b4e2a543518225110a2af2033c04f00ce2a440578a97124e0e5a057c04f00ce2a4429d8a930c92099c44c88d10dbe06ac543406786e6013c5498025152e192414f87910366150405781ab0d82137454387190dfa0cbc54788ef11ce019c0d4883b105612041a294db1a020bbc14283ef103204dc10a429f952a0dcc549804f0c9202bc0d58541150e261454883eb2ce506ce0d98a930c9216ea0d9c0af152611ec5458667283e0c4c546876d03562a1c37e80af15261dec54a86a30d621ccc473856b0cce0d020d5c0af15262a0c33480eb192a013c0d5935f151d06ae0d7836d2932152c392944681d702bc9eb8a90815f2a4c3bd835f150e02bc54884430a6e03ac54593e32b82199c5378897062655bc39193450ad617f43698a9503560a1472f8a82835706bc3ea40eb952603ac3248477009d03ae0578a910a6e110c549936d150502be1af8a8706b62a4c1208c95009e1924541837f015e5394a4781ab026e2a3c075829f151502be64a804f035e526454980d3036603ac0578a8b053e0fec54741b3853206ca1bfca9306b60d7c5438a830cd23254027864904821dec2b883b701a6033c40c87ab151a0dfc54286bb151e1bec3f243b786be2a1c5498c95009e19241ad948f151e0a7c1a0c47b1515019e549877b00cd099e5498a91088623f20f4c00303d20b8a108c9271059039607286670f1208e4422883d10861f2443888c91eee119ca78807d0bbe191432094a30c0a1bdc457856b26061ad41db40e18a72084435280e0842317fc332958681c314e434f86d71976561c33187b0800f238406f80e1000e048c3cc41bd818608420c3d0fb02f7561491e412b87ce1bba059c35b117100961f5878f004a04ac0de80b305be1d0438682670aae59e42a9834128e902ce095831307d606f408e80250a92154c28f855708f602cc0c38085066208bc4ab879b108a009c3ef9657277e300a059c721016605ea095c1bd004a16242ab812b00aa11ec10b80250aa606f409593e50b3e0f7c1ee82830b0216241928418825718c41ba83eb025518c613383eb037a1e3c2ab86312cf20c941ba86990e8118c613383eb037a00942c085490b12154c28f8557263a005c31888c714b518c631891c70e3518c600e83752e35005e00b888a85ff54bc3d29138837b155c01285530a92566c3a48375079e18c43c787410e161c340bb82e70b1206f41549555063e1cfa0dec029037a4b2417f821a8e930cacacd412b804a1d246de812a804b0dd43a3837500491b2e365842f2bcd25667b787eb1f89255e65496ef18651c6e0278085024a009c4b88c33159a304438d495588fa27aa4a9ca5f17f92506868881fa00212b4883464787ce01141ef86f2808b18fc1f383eb008a0fdc1ef8c530dae48fc40595850a46533c4c4841f093a49ca022c3df008a21341f382e5278a191c08d869b04ee2504b10404587ce01141ef8c532dc209dc88b4447873a170440f8429088e42ca4a6c67b025e22aa212c42520d5149622e88db004e149214ac295003d097e624825e80b70c8c9ba805a92971cbc39684ba928b0c6c02747fdaa124ef415c96be8113065409a87fc802f005c01080890ff9250e0618e65131a037c07080070f31250618f95f4839f1f7c0cf81cf0e71002630f8d19001223da417d0d322f635cc91a4749887211ac93b854908fd16f612485df0b7a55e43a495810fd90a9e39587ac8467038c11982a68fa303cc4174341868201d231ec7d10c7a16e249fc155027124f625d84a71e991b16a6b938d0d8a52ea49dc3a721aa1cac8694939af56158a1bcc379117124be07080f8925711642b247619ec21d848364929848a12e247ac1ed12b2079c4dd45b7a37242d48ec880b1f3d010e85b839d008617044b585970b6d22f646788f50885087e23488bd067e0f4c1e893d1143e087a492c3e50009010e02189fc9203072431fc3e700090726002863f07b63c0a01fc1c9007e54ea31fc63f07d63c2a31fc63f1e12129c786463f8c7e2494480463f873a18fc527899c92030e7448085ac924b104c00249019e06) (q (ReplayFast.packedGroup 6 0x3b6a288a9881d71e5c04c40b182a202c204cc099175603ac0a88ba701f22d144c88af917522aa40768ba30ebe11ec5d240ed81322eac07580ec81f32aa45d480eb175a50f45d18099175603b60a8847d174d03ae04c8bab004a2e9c070c08f014d026604c80e11759026604c8ba3175203b45d38aa904761b444db89b30a76037e324860901d616d204cc0ed174e03845d6809915f22ea4554817f01bd03860708379168902660768ba70132037ea288b44813303b40b0841b17522e9c3c38aa9047626dc4d981bf0a6e08dcae0889b113a228c3e9887925a601f44a3830680fb037c09380f900fa01fc0b285c70132032caac87bf020e214c25884b30b962352093c20701e205ba06fc1690242049c07c80f5125e037a076c47d004a2eb40768b45065a264457c8aa904722ea45d1864904c60d6c0a78b91062a05044ee972510821d4c41182f905720b8a0a7c32d034903b65548ba9287a11f45d140e1955200941288ba68163021c5ee40919172001a00cc01900420a3c1c94007814e05840a78bd913b2276c3c380b116a20eac29c831327320d6c1ae8bab03f6145c0038bb505d2047447080b9136a0244070828309ca223a070c3eb2a7209e4a1f81e308ad001e29c87870186086400381bc81635574053c0a7160a08445a8882d06260fe41d793c91755029e108879d15c6053c3ce8b032dce17cc1ae8313191a0ebc57c408f865605440a7823b07d6023c1ba943f05c60ba409a80a7000a104c0c483b30d0e169431540a786560544047837505d20fac053943e811f55745a7832b07d60dd4174943f023a147c1628ba903f6023c5ce40a781c2029c0c2817d08261f841d940a78aee0fac070802106560ba4096813502a21d1c28f82e302ee36f40a7955d014e0ecc05a828f052602c4056857501524f346b8954110f616ac9b4894f04e611dc1418bb90bfa369a054c32b07d61044a0d82790bae112c5ab40a78aee02a406880ab014e54144a78495097e5502070c32b05d205441f587472aba063c19582e9025a0f5c0a79763113a23241f581510e8e0b8c4458dbd026a1f5c3d4819101c23cec35286d700b205841d98c6b19e20a44076827921f21c0c7a240ed87ae223c14140e18dae053c0a8955d010e15dc1f5818508260ecc2bd811301da3a345a489bf138603820c8c32b05d204b41eb888b026a04741f581510e8e147c171814f2aba1e0c11d84b5073a063c1d9975f0bfa0a0c34393d0831f114c98d4151829e021c5ed879d160e17ccb738313062e2e840c78b5302660ec40a8418f86b60d7432f8bac829f2ad40438ab7029e2a641ba808f154e0c7c1d793c71551053e1bb808f154e0c7cb5e8128811f0fac18b82052b81021e0c78ab5010e00d418d84f8810f063c11e80871556514454c80d9011d021e0c78ab311fa228c423808728322a62043c18f156a2acc47e88a3108e226446886490a761df41b986df155206440438035047e04cc04785f1029e0b84069844483230c4c1c4418f869e2f641cb838b02ff04cc1958191076207840bf818e87170d3c5ec83970be65b9c18983f906be07f45d5434f87160d3c3ce8b0287170e5c11d813307160edc1d897631146211c0a88ca9070a0c5c5c885f1031d0546099823f02a21f74ba543b787160c4c2f9438b865604cc11f823b076e2e740a8974b00f61f7406e838a876f08ec3598317265d0ec606e891500f623c21cbd45116a22d3c1a7c23b0efa1a8cb0f8537105a5b9c374975f112e1b4c39186770ad50c1e23b8ba4857f11ec5df429b960e2b8ca1e804e84a322e41ad944c84172bcc5a08743163907e61d884d683eb5064422883b0fbe0d8c2a286fb060e595c25294a48277173495b87f104b61fd43de87ed25f61f9ca9995352a7632243e840739116065200ac0232cf20f9c0818283050a555c09d82732d0254e4305859f0b5217dc085834b10620b8c3c9801500e6153400e81f48277040caab967905320a6cb13888504a236741008793027601cc2a6804f003a471a09dc2bf067d01ce0b0955707ce040c14180232cf2147c14c829b023a07e43bb85830f261534b8d8201003a01ccb138d9d238e0e5a039c51f050a058410581410276570403941f984a209ccb40860b0bee07e2128d6270d9a0d3a0f1c3e702060a0c09a81d78d0e0b8a097c58102060f9c1418413136a07740f18895115202b43f081d7051e04cc094812f2e5613bc3c9815d0e0235c20ebc1dd03c62254270886b03170c0c171412f83c6104c4da81dd07ce040c141889511521f8405680b5026604a409b812f08ee156c0c5864d09de21ac22a8e2883170944262876682071604196818b063e0f3c18984130a3e047415482852b820c4c44f810303ad0e5e01380852bd6013a1bfcb3f0fc631321a7d68f069d0db613c8492868b06b448e86ac86872014ac2922086834a9c402926685ef433c43790dc85df10b47f4429f9f46476c8de880b2171099e340867d0cc61f2a0ecd1f3240e07647d54215a53a4a6c7ef929524de171443941a78cce4b8a06fc0df2ab1068e10181a3034e228417b88f082070c4c4248785020601ca0ebc313063e04ecb1b81030f0a212209dd5c11575040e0a0806a80e70fac5cd807317e903a632d92570946488200ac2210eee04740eb828509de0f441f3855d2d8611dc26c813b0416) (ReplayFast.packedGroup 6 0x29e2a6865c8133022402e800700c6023c0488b4d156208e4195941906c620fc46880a703ea15141098bcb0132240c1b38b9b062e46aa053c08900ba001c031808f156202445a69419108a1f7c11c883d10560cac28f87fd01321c7c2af890313622e6a048d55d00c7022403f805d00c62c02044c091004a01fc02e8b0517ba26445a883630111024604886a300fe02c401a8239014e037c9f38cc115fa1acc26d812715ed037e03f803501221a8c02e831307f207cc57f852b023e0d7c07640a780fe00d401280a7010d02c6048808713220cac2748325000a0c5c5538b43287a0382048c02500fe2c1c19584e9064a2e8418b800480ff0174043809100fe00945ee831b2d6221043e980df16a613fc0928bc9063202c206fc373012201fc012808700ba2f74b58884110461f4c18d84ff05822f24058cba109b6049a03fc09100ba05840318087000e01f418d96b106ea21043e9882300fe2d34094831f016101fe02e816100c62ac4043807f1762001cb5888410fa60c6c06189a7040e2872058c2c1173501fe02e816100c62ac404380072d6220f4415884110461f4c048807d06ea0c6c1f5841b09fe0b045e18b9b063e58cc0949307120202646b48b4d057201fc8d690a703fe17243f3409180ba05840318091000e02c4b348b4c816301740b08063012202c45d88ab1010e001cb58884110461f4c18d83eb06e603642d884ff05822f0c5cd831f01ca58cc0028bcb1b3a153c0d640b180ba024404380072d62210c464884111b20c6c324867f0ea65942048c0870162017406f9419287a59a44218bb513b2276c464847901222ef206fc23502c2037c075831b0d4613fc66086ab0d6603e418f8005020e042426d8b4a82130c7c0f9410789b62f0207ccb4317322e5c1b997b7291e136c09b80cf0986216a075c087046a058402e8b51179e09041b981b10a965edca478e1b01b2033c5c08003176a15bc14181f30c9217f41fc8e5881bf021c058816100ba037c5a880eb07f214fc42188c908f611f45de8769176903ae02e831f01ca2f1c07580ed83fa0262075c5472f69039618f9633260e026415c835f0ff20e1206fc52b010e08d43c4831b2d621a8c27f8225107e330404c88d10d661cc432485e7192a2d2cb198b42816308d402e80870f122ad418d96690d462a641b980b1155e1bec446852b14c62ab41af8aa9192a58cc5558aa70c920fcc476873081630dccbdb948f023a000c3bc81f3154d029e23e829a8113009402e8087156a2d445ee943d176a14c40d4400797aa001c058407d81622f5a031c0a70161017604484ed09ce039403188b9010e01f45eb8b0701d617cc02e86bc80fb0cb41f384e109da139c04380e50472018c30b83eb00fa2c045e181430506098406f8b9b0d860c9c98c809906be0e141528845107e20ec46897b5065e2f2c5d880ed02d20f540e7864d169a14342a7813711ca0aa2076c3db163d037e18a87452a4214fa03ec0e5010e5d8c44d88231102018c45c80eb065a0f9c27084ed09ce185c368805d0506098403e8af715fa052c35d839505fa05e457f407d810e17cc29b945104720c544d689af01be021c2f98315135e26b4bb1889d25a6226c43c87d3114608e43c48b9300fa251c23b8b9481cb018c45c8ab701ca2ac4075833301da13b42708035155a08dc44d8881104601745538315021103b603188b901ca2ac407580ed03b600d4196805d000a0c5455340ed81ca2ac403188b901da2ada072c4e70113185c0f740638c2e018c04480e5156102261b986170112039627381ee81c311f45c9408980c6241404480870f120d6cba988450fbe08e45a6854506a22c0409293bd06ce0262044c35b00c62f5c1b9808908fa2eda048c0e5034d022604387892ea6210c464808916a61da423d8b488113021c3c49753108a1f24a1e822d057d021e0438bdb004a2f4c1f58375121203840484087810e041c5a7808916061dfc559823901f22f6418d86a3029a053c04c86fd06be298c4d5852b0d662f340f98b9c829f2f6400286a3029e04743bc9583173a58cc5e2414f84821604a59414d81122c0c07c8bd90d460c6c5598239063e27e45ce40f9865a1db4043c107169e0224581871f17a603ac043853701f1041e1b1810727ae2f4a083c0891606041c5ce8315156605bc23e8bb2820f0d8c083942d17a5041e083814f17b1022638f808901622f4c4c88151169d02260448b9d0e3e0ca40c74089811205fc5ec408985d61dfc38f8ab3066206245a783630322090c84284eb0a3e022404c819f029a0bec16b96bf14f502262758243066205344e083d70111064638f818f83122d3ca288bd28313064c4c880eb17a505fe38f86d1136202c45a7899117a505be2a0836301862294af74151820e2f62093c31f0009041ea0c883f11a22acc11c81f5042626c45e68ba912062e7207cd5c1062a0d645ce40eb81620fac3c5809901d62adc5ed80f916a65b9c1ad832d02fe2c1caec85f3112e0c544158ba10d864c6428685b11b3a0fac5a980b10d860cb498c850d0b620a1455b8bdb02fe2c1c11d89df13c6185c083841b0346049c9b5963117a21c1c6bc83471a362f22093cab704760fac05884e1035a2f242a78d7917a1041e0588577065a2adc11d8107179235e45e887130c9a38a2083c4e1097d03e655b835d2899))))) (q (q (q (ReplayFast.packedGroup 6 0x51044878017092a049406880ab0c1e1854430856317f104961218017026a049414786e0824b009434c8d710b56168c4da82d507d611f443085630a49020e07580e1023e043400080451e76001c09282991222020c168944706ae54143b1855f26d214f2041c3eb033200040228f3b024e12bc0c6894f0d221d1c0748082824f058402280d100e601643819546824b0fac07580e1020e047c0868001008a3cec13c810f055204941689499111d04960228da907d6066412c87f50f6a3cec0b080011ae255046358d9d0b56168c34a936900422184a7485250aba561423b85ed2a8e343c6509114821b03ac00087590219048e0228abd161e03ec07187870a3104361f5810701d6038400082a9021a0b44148888e823f0db4083c04505060384a9c83ed07d6038402280eb05160004083829908261d640b0818502fa2444052888b00b21c0c1e34107808a0a0c07580010552041c09a8686820f038400082a9022e03ac02282830bae041c08683610696162c1f0410d821e59e4635410781c20004154811701d601141419539020e001c12286e700de16ac2ec8d7106960a3c1f08255021a00543a38792821b3a7445c810d08360f8c00e85651b5646da086c8b90da201146d4958528c649248dc924704be1cac43e8a5c820f01141418001020e561420d810d058e24d2086c41b0002011415489f3003a1a1cb7440e181c203ac00082cd07ca44fc13c85fd021a1bc41f58045073600940768b650eb200945b1837d000e0aa414281d4821b0f9489f8279000e0fac08693211b7a1bac0748d7e821b0f9413c875907d6066412c87f104b644fc00382a91b3a03b4074871f1b7a05dc187821d05a6106cb3c94750c3219440c340ed8dd635fa070c0ed01d60384022839b05060c141818001059a24d489f804505060fac13785d705520fc49cb86390c6a08842c3852481c303b400383eb119e04340b085d70dde0114141830304da09bc1758001227e0b341f8807305260aa405c80ab023e03840bb863c823f0a2c12c87f3105225cc18e91a5163d043612283eb0bae03b4377804505060c14181826d01d6000489f83f101f2095402882a91b3a5a3c31c852504421e4c0848ded07d90426122821b11ba142c2a68ff3003a1d2a076c0eb059a01141418303000203b42748001227e011414183050eb259e41f589b528ea5a3c31c88a6820f1eb402282a506025ee48ee40ed808a0a0c136826f07d6175c2dc861901da222c0c280f9814a19ba076c3eb227e001c07680e9120a50fc00a8759136903b602282a500761eb41f5828b04b21fd44288759055236742ea90c32ae614a47d291df0616268a075c00105d103a6022809081c30114005cb6316ca002c1be409196c60df40b98b608107118c755400185ba0a840004081860a1f5a005c0e301ee1e04040400185b20fac00080a707ca561400683d1001616b4256829e801b161425683a080170114ac2800b008e173c95b87f50f6a12a40068c67095a03a450f9262801b12a44268471094204548268a1f20a1002e017844d143e5c4a000c3eb008a011c15c8199256e1fd43da8091032a0384b8282f10f66020c000911704f2002c1b3837306ea082c212800d11d5002e02281952e0a013c0cc8047256e1fd43da808300161fb498485d707da0a0c2fc8523299e10e4b61964509e21864200922481230f94022804701d603e41e880ed09b60242076c045008e066495b87f50f6a11fc076845f235e1fac8dc40f9808a011c0758199256e1fbc43287f50f6a1fb498183d108fa03b42d691bb237a3e548d7898723721294185866a81db011402380ed01f221348238115207903e663380e9243a487c91084ab02361a6c36b88f30bc60c2c90a40ed9eba319c7da40eb808a07247948f25022a0f4478d40e581be3d72070c0450e11037e06f8fc2807f00fc8a940df89563ef205dc045008e21347ae813b202502c60228ec313ca3ca2053c989101625f2046cf5d20925f3c8094045812a0f7c058808d008a01344a680bb08f602c414083e707d6360c12c87ef10ca09f403d8901008a013405380df0bea16c206fc1392d4259e410b810d0b12126205fc945118a2b346198b3d09f502ee1ef83eb04ee09f40588281008a013403d8d8304b21fbc43283e7011a24044a6822b014e02ec1b988090b620a54a7440bb927e091a053c2770502029a058c47d0836561404683e7008a0f7c05881bf1152036404b84cd1f7502c623b8929008b09f402240a7ab0a251404c40458502011204cd23b09124462048c2e5092a1b1a047c0fb12a62af43bd84fa81135b8c3c885130e7d021e41387d680ff0c5c5fa407da68a0c8a031c28526c2001a02ec45708fd006623b8c14800f0174044809900fa001c031808f01222d344e689d1156201fc0438789016235a40fd8b9b062e14fc42287df0f9200645d885431286067409186ce8033022402e800700c6023c043809900fa02440588d6903f62e6c55883170a7e21143ef883d06560dd428b81c900322d3411c89cd13a201fc174811d1116016405d80a7179502ee0d0852d03a202ec05f80f10f32051431140b1811201740038063011e026403e837501222d3455882390656105c42287df01622f2c29695fb2cad02c602e8089000e018c0478ab101222d3411c8417108a131c5d8809900fa) (ReplayFast.packedGroup 6 0x146c329846b08da11ec1228793057a1442008c0a900c6008418f802d0dda0f3c00083dd091e09643f69303065609d416d8045002600942488dbd02ee0914008805d08ea17ec22f80e7092a299c1d486e28023045c00880ab092a2fa41e083a914cd02ae2ae894f01563672009c02104ea0cb418f83cf00020f7424782590fda4c0c01686ed022e018c05482db008a004c1078a731a560f3423f845f018e039e39a869d0051031e24a800f050e41ea014d5b3076a0184772401380420c7c01686ed022e0b6c05488d3000e09d419583cf0002018c1898565079a11ec2c3801312c200a4aa08495066612dc00083dd091e09643f788650fe620d43f69303008a1a7406380e70ec2237c113860305961a8c1b293ad0eae1dc46c740e7809e06ac3b88b38818f0a943d6952f23d900a6a15851d0c7200a2055c2d12856194c1df83bd052a0ea49cb40a980420c7c01686ed00c6045c00082db0152127cb618df91d1102a62258000814b0dac1c4408981c6039c0634083859e094a036c6db09910166b15897880430fac031800500020f740228283000e00b4036806305d2043c041802100b22e040e18089004a02943939441256a034449c9390814b009407d8abd1d3a11f44a982a313d502261ee804505062e040e182990172015400381231e7636fcb6483a50eca2d5a02cc001005a01b403182e90106008402a83dd008a0a0c00382a906920a3c12a827100de0d841148059092255744a980fb157a0a8c1d289ea80b3011402c890f07ba01141419539091e09643f69303048a058438183a508fe117c7a288cb1e5900861ee8045050635c42d585af0b4609cc0108dbf28e9020e00083dd005a018c174810f00aa011414182c904da0c14181856701060e6c2ac804507360aa43f082410401020e02a83dd008a0a0c136856705d6123c12c87f31052001c0418b81014a0344055824502c20c744b980e902ee2d5a041c05507ba0114141826d0ace0aa46ce80ad05261f841f880830922256c1d283dd008a244c23f83cd181a117c24282150fd60d4c92c408380aa0f74022828304da159c15482931b3a0bac24782590fe620a4003824502c20c744b980e902ee02a43a3406d80020f7403186ee805b00041ee82d9008a0b741ad8375000e018c3778195000a023c031802d0002001c044800107ba0b640228283060a0b341b3815708f600041ee82d90dde0dcc02282dd032a0dd474e8367050609841ad82b900da020a016c001005a02266068494805b00041ee82d906ea0114141826f04da0b741b9802d093d016e334805a81070dcc74e837506ce0d6c1058717107a4d14041837f0d7e1d0c60b40838cd20c8c9ba820315c2074c551406d8e2e0c6c41e8a1909a5018e1ed8000805b01142b2855f01ae0e9421f8874803f446436e923a802f411c8048dd31d85000600b82db079e0004022831f04fe175c00f890d005a533c506817504d2299c5f483c92ef100b600b8045003e24341e782db008e09fc12e87ed25ba4bec18f82750332001c00082b9005a1c44b89900b083a38246768dd30afa363c3c086b30cd2583411988251046204c31b93610672189c04f828c805b244434d8495056e130414c8be9041e01e200fc017079e011416d804704fe09743f692dd063e09d40cc80010572007c62991170e1205d467696e11ba615f46c7960d2d9e018a00fc01705b6007c36384db0929007e00b832b1d3a09fc18f82750002007c14c8911002e0f3c02282db008e09743f692dd06260004b89900b083a38246e9857d0f0a2c6200fc01706563a741e7804505b6011c13f825d0fda4c0c2eb831f04ea0cb4003800100ae1bb4142811709de12dc00f82cf06c20a3c4cb83c1078a1e8453e866102ee3a3403c836b2b0a03742c78bbb056612ac083401f8002005c13f831f04ea0b6c1e783132a8201140238199000e5c4c8058e091b1e1dc46764017802e03ac000801f005a03b400b80eb003e00b4044810d00da090409b8133021e06fc000948f2d86020c08f8d7106de26d41f5847d012e02d4a7489eb099a242a08fc017048200044da81af051e0954008874e8107183c30a89b50576020a086c241021e184c30685052eae1e440ee83610e7d01b6022806c811300b400f801701d6000404480ed83d60a642cc408981d6007c016808907d6005c099810f000e000415482f101da183c30a808314ce0a4c1e9888881db01143a5808b957a2c3c0b980fa8113005c09981290002011414186ef126a0222016c2cd000203ac89f801f002e0fac01682790dd6022c0f58bf8811706641548d9d01da53a444781872b0a18643e5923e805b04dc0008045021a0a0a00fc0eb003e005c016836d002e04cc094813700020114141812f126a022c95c80890482044c4da4089821e0fac3c985d70552045c044834b07c20d82044c3550e7d00b61b6811e803f185c00b80eb005a04dc099810f00020114141812f04f65b8c49a92b9003e5354044401f80020fac2eb82a9003e00841388082803f045c1f5801f08ba2fba016c137059a142436180cf023e09e437283d9005a18cc1498820823f04dc000804505060fac086c5d701c30c140704107902a4d1442f883d27c62c3c42a40e186061f5c1f880cf0cdd020e08b836118d5005e08f810701d603840008045021a3cec04180250486)) (q (ReplayFast.packedGroup 6 0x19602283cf005a003c32587ef10ca1fc412d87ed0b8609d418f832b065a0c4c00083db00ca0104054811d017a031c33a83cd1bfe190c7728f49073e3cb2063c045054a01147a4825f089619e403540bd808a02f42178f42817b01141528041002219e40358437122501ae027823512ae21043e9816d040e0504a028ab880cb0f6c022800f1d5d0046022825f12323d3a007c3dd079e004400783db2535003e01d83dd0022095c3f680010b920f6c03580c700ca00cc07e8593001e01843cf80bd04464a0a063c3dd1fbd01ae1ed83dd00223f7c032842f252901961ee8011005a1eb401d82570fe623041ed87f104b61fb496e8275062644bc94e85c900764bd412f872b0b2e166c30d861d29961aa43c08064802309d41e795790fda1fd43f787b510ca00441ed80a901b63f8403592dd0b8600ec0009131232e4a7c6e98e110912570c1e6868b0d6619a436a80c724ba1f94312810080d704741e782752af21fd43da802d240e1fb496e803b0626000494b9131232e4a7c3968dd312460f3417986d500d6260206dc0a9023a0f6c00895790fde21943fa87b50fda170c01d802d04ea0f3c189800101b6039c2c98427079a031a073c5c300020f347e38e33100a3e347c08643073d036e06d842f0002164c94c83cd0d16018c92c40c7a6065a4cb4a80bd044620cc926800f24a10046abc87ed26060cac19683cf0626004406383db01520474225804f079a08d44ab88410fa64c94a97925c818f0044abc87f50f7a00ec01683cf00020f6c7f09207252e348c14e9163018e49c2008d5790fda205c981802d073a0cac1968313000202a408e80110a3e040c225804f079a08d44ab88410fa621e4992952f230205c425881410fb10046054811d2af21fc412d87ed25ba00b413a83cf06260f6c06d80e7002103a636483fe81cf55e43f8825b0fda4b742e1803b062600040739299225a464c97a825f0e56248c02f8dd30c36187433c879f05e615b438180f32a99039eabc803b0fe620d43fa87bd079e073439780cb06ca504404b83330c3251d2008c747007600449019209222632246b587291c22534c56740dbaaf23eac3f8825b0fda170c0008fdd1fc63e3432a885707063f347c480c7886e3142055c00105cd02a600082e7005b0a841e782df005a0f6c06380ab008a031c054842f084e3d247638f431e62003c2528f38818f01147a340ab87b600b41ee80451e8a0f6c01680451e920b7c1ee83cf008a3a7c12e802d07b61fb440b835b04ea0cac05584ab018e1a2ca7d8ee51e8601a42f0843f14263cc2063c001008a3be2055c0451d8d02a60228eae80d30e64027402d87ba0f3c16f80451d3e09743f6881725ba123c1ce802d07b602a494d82df04ea0cac1e78001253e41b48988fe1232e017c6e98e1101fe567417984ab052e0dcc53b91631d3a01a421840a987b600b41ee83cf05be011474f825d091e09d400080a901b603f42c9929d0fda44bc34581010c420a5c8b040a987b600b41ee83cf05be011474f825d0fda205c96e8275073a000402c842f0b2602a4899805f11be4a640078297250e459404d8222815300042c9868b00c602a41e691228153109c21785e1052e0f3492c924d22aa003c05440599fc60b7c02c80451d3e09d4195868b1ec253ecace84ab1f020bcc2f08e11052e0dcc5098f891d3a10cc034c2ab0676188c4344063871e16f2016c3dd079e0f6c016929b005a0f6c1ee83cf05be011474f825d0fea1ef43f6881725ba123c13a832b253e011474f800120da44c47f0919700be374c70880ff2b3a29dc04484ab24e20a5c94b843f06e60dd48b18e9d118a004a016c3db07ba00b494e802d07b60f741e782df008a3a7c12e87ed102e123c1ad827506560cb4189824900c61a2c03484ab29f64a54897844b05ea013c11a838109be210c51a8c331246232409892e280d30f74835406387ba00048ca402d87b60f741e782df008a3a7c12e87ed25ba0d6c13a8313005a44cc65b80692dc100b616f83dd079e011474f825d0fda205c3fa83db00c6031c3de835b06560c4c016959d01ce013c11a838102c6211400380890e7202aa073c3dd079e0b7c0228e9f04ba1fb440b806307b600b425580ff0d1609d4063844b225a057c21b926c805b0f741e7825d0fda205c16f835b04ea0cac18980e7009e08d41c088410fa600b2073c68b201a178421b8a1320ad031e7f1868b0c9e3d84255959d1fba112cabe80ab86e60212031c3db07ba0f3c16f80451d3e09743fa87bd0fda4b741ad827506560c4c000880700b24064255910d232638442258089009e08d41c0816306e621140e0808480b300047c6402d909a25bc3458141027a0b0a010ce9d00270ab419e4011a40610dc0ec4001805a000401083cf05b609d418f801105320f6c4888013093e079400080d9106e168c2d0891107b60f7424782590fda4c0c97d804500c60f3434e80c70e6a02ac014936308be0ccc02c82d6818f116c98a846d12f102ae82b9269094a49ca009c011053200b4010831f122200041ed83cf07ba123c12c87ed25f60b6c0e180ab1ab25eecaaa85a3012e0b5c199801281570044227800081531dcc92840138026018e8b2915d094a4052009c75d26c649c2008c021063e0cac19682db079e00b4376811700c602a4008943f1832127c08d96c31bf2) (q (ReplayFast.packedGroup 6 0x73414e872d24561f341b24017801e0f3c02280131e4e09fc923803b1b064adc13a911f00be3f043f692dd1c2200048bd832b0626412407f8a77245645ec82480ff05ce492c04e829709563a748a892432f7e0ab421c97251461004e01f801f00260b7c0228017054a01c43f682990042106c20f87af015100fe00f801700260b7c00783cf008a0084017842d02063aba010c01f2e3a01c200fc01305be011400b82a500e21fb400780011dea3ca41c18eeb0532004c16f8045002e003c1e7801f005e040c790401f808a003c00b801305be0a9403887f104b63ca497a861f1e3a17243f988c10e56000477a868b0d5236a412f8781023a0c7c195832d062601ac21c801e802f004c1958001002e01440f4802d0041005e13f8275002e00ecb7d87ed00260b7c08e800f079e0084216803f020658947d580591fda09ac7c24059885a106c00094e91f1a22ec1c18f88807f10a4216838d0076172400082490ba23e3c7c18fe90bc21a2cac08cec8043005c01d971d2df5005e13f803b00260cac000801703d2008420d8c428043004c00081e91b860084028800f0656133c22980748043004c00081e900a20b7c007832b079e104cb50829925e214a449b881b1345005e01f800f24760f3c000800f0042167400982df023a1724189801723d63f0c4029221120e09948a94017807e0f3c0078017004200042ce803b2df61fb400982df07fa0e0ca748c51229500fe1e7800f004200042ce801305be00ecb7d87f104b61fb496e85c90626040c13a85d11b4602341c1872b0d06190c0318e1129a6363a010c275002e0c4c034851f2b820c7c009811d0656013c196823512ae21043e9803f1086232416f800f00765bec3f8825b0fda4c2496e93030b920f3c1fe802124924cac3c482668043047411a895710821f4c01f85c90002008402c88071f860d0c1328d6322a5016608e823512ae21043e9803f007601649928025184254bc23f83bb243101a600b801305be0f3c3a388c506260c7c08e832b009e0cb411a895710821f4c01f8843119200ecb7d87f104b6172400783fd00d24924133932a80d300ec91f805984be1cac97a8677159e2fac61b861d10cd00fe11a882d02e205045f184db17c9005e00b843900260b7c081841b001e00ecb7d87f104b61fb498492dd023a0f3c189827507fa008492492290c3e4bd2010c5c90002008440391211f862014916826501d23842010d2f50c3e489200bc01305be003c01d96fb0fe2096c3f692dd0b920f3c189800104ea005c00f880722423f0c1328d8f24923844a698cec803f003c1e7845d00260b7c20d800125ea186423b832128ea02d4376401788ba106c00089a315da00648a2401381560a8400082e7002e09fc022800f008e5bec3fa88510b92007c0098ccd085a12b47f6401384fe007c13a8045001e011cb7d87ed102e0cac19683cf0002447432c9179249253ec14b85b10766001c8a78e9d05560dac009401f801e0f3c82384712b09005e0078045003e1c2400f8045001e0cac1e78017083600bc22681e70b0211fc236873d2e25005e00f801704ea011400780472df61fd442887ed102e17241958ccd06b60114023800101623bd47948ee10d1653ec2f08069142610e478e401f802e09d413f8045001e011cb7d87f510a21ef43f6881725ba0cac1e7803f0042005c01f827504fe011400780472df61fbc43287ed102e4b742e483cf000253a405380992232167402c923f003e1b546e98ca11b1e56740b380f106663674009914a804300040229573223245d47dd923f003e374c044868b2b3a193c14b85b10042452a031c08d223623a47be403f802e01140078047079e0a5c2d883b3000e00fcaa9832b1d3a09d4b7d87f510a21ef43f692dd25f6003c1968313000255cc1b58063100e3f0c89091530112374c009953480c7018c7be910b0112221c4bd953a80c70dac74e881725ba1724000805f1ba6018c04480bb01fe567453b80130e6e452205dd2fb0b92000489e87e72a6a1d0ca9d40639f163e1cace82ad05560cf201fc32b052e0f3c2d88e9d000e09d4022800f008e00fc03184a9095a0bba031c0010b3a018c046c9332489018e34584ab00c60f4490d403fadf61fd442887bd0fda205c000957301be00fc255917722360234a7d403f807e4912046c0890b9200042559177229a1a2cace82f505e61f9ca9d82ad0c9e06d200bc00f079e005c0539042802f213413a8045001e011cb7d87ed00020a5c00b8ec31d763afc75e838d0bc2321a00bc3cf001e011402396fb0fea21443f8825b017a0ecc2d8832d0b020dac224832b079e16c474e800704ea09fc022800f008e5bec3fa88510f7a1fb496e95730176402400b8f5d202602340448012817b011406480bd1d8612a476440c9915a10a460540bd909a55cc072901319124112054c001008a3cdc77b83831dd9019622c807505cd00b620d867a801f003c054800103d20cac008c44f1885003e016827507ba0f3c1898045001e0a940328ee71ea23acc054801102063d12008c0451ea601c43f8825b0fea1ef402085c900023bec1328f4b085e073447480110192032c2cb94d30915019602283cf005a003c000864b0fea1fcc3de883500ca57cc75a8efd015202f4063c1031e8d02f61528f4d039a0a744a58f3506ca0ccc19a8d9d1de1) (ReplayFast.packedGroup 6 0xee01f801307b60034022800f0392000400e803b005e11342c085d31b3e11b447a862c807f106c01dc00d008a0f6c6d4800f0392561478d8f25022a3ca2010c135032d003e007801f801a005e00088b2801f005c1e9800e802f003402c801700020b8c0078021008a0a0c15085f900ee1c74a74821f04e5003e00f800f002e01640068001000a48f413c9197253e49740b59130803f00ec0078017007e01646c192b725361fbc432800d07ee0184a96925c802f0f441f280130042106c00680450506005c02882c7170219ea00bc03b00b2360c95b87ef10ca0034010841b001e004c00082e3002e018400f842b00c6128402d928f0d4e100c2e84063a54a37040f683750ac9016e215841b06e212842d9805b24c1007e022801f1fd50186923924b06e2487a00bc03b00b2360c95b87ef10ca1fd43da87ed26060034010800f002604742db83411f4246ec8e084210942005a02dc40324a901661e6800f001a0f741ed83f7007609743f78865091e4a6c6e5925c804300cc010404984e603440434033801a000462b402180660084007817a80430f44019800f00760034000802104f2066495b87ed0fea4b744289575237645ec90f82ed223d0086007803b001a09246c192b72b0a1fb43fa87ef23763f0490f924726061ed443280612bee0084719403f801a0012019c00700020034171837506ce0dcc1ad83db07ba1bbc00783f70076011414182570fea1ef413082490066022401f8c3315be305c6268a75171611f435c8c46807f203c3bd80588067003c7f040219a1e3774b00952f01e603c42bc81650cce12f433f401f8b2a02ba007c00d00020b8c150800f06ea0d9c1b9835b003e00040228297004200cc4058593007e09e41f693d10bf21abc47c94e8807f007c01d96fb0fda1724006804500920a0a019c00f001a0dd41ad837306ce0a5c01082f1000e00ecb7d87ef10ca00cc13c88eb1fbe164432480588067106c00783730026007c006804505063eec492801d2c4a0f4cb508f7f02c2235a010c007003e0034ac280330042098413c86ef007e09e400f8001008a0fb423b8750804300340228283229617f40104033ab0a3eea007c37506e60d6c00f803b2df61fb498182a1052e001c035806304c209e400780331016109c217975107a255442e88ddd243500ce00f803b2df61fbc43287f510a200341e8805b2a6210a4ba8806900661cdc2e8406992b24fa439b8fc880b73f0c7ca8fbf06e23ed2007c261000e00ecb7d87f104b61fd43de87b50b922314042822f00d20e1c044883d268a016c007406b800e007c01d96fb0fde21943f8825b0fda4c0c006841b2b0a018c130827900d20f4423e807100d610e418591b1245a0dc490a40718042453a035c45d07de5d4420d806b1bba2bb48a3406b88ba4b5c1f797510fd501a613c958500765bec3f78865001a242c7df8fc306e20f447da4063801a124a024d14b0c4248fc88c868b02020f4c90c402180765bec3fa87bd01121fc412d87ed25ba4bec2e495352a764cb43f395330dfa067c33492e30ef603cc46187a7268a20ac1919507067a1794a65401f80420f6c006800105c6003402283dd000e0a0c130803b2df61fc412d87f50f6a1fb4981835b06e60d9c1ba82a1052e1bbc7ef801f007e03f4213806300c2343cba8970902c20ed4061866d0d7e4ba200fc3dd001a011400385c9083610dc23e801f117a1cea010c3db001a0004171800d008a0f7414183cd000e098401d96fb0fde21941ad837306ce0dd415082970dde008401f80630b2223ac02484270aca5d4423d8ad301862dda031c3dd001a1bbc022828304c2192402c88eb0092109c2b2975108f6052456a4059801a01140a48ae0809323ac21788e2807f00ecb7d87f104b61fd43da85c9010a19c441e93451056016c9968dd72896301a010c00d008a0f7401d96fb0fde21943f8825b0b92106c225847d117a00849968dd71c66456439491568043003437780450506098401d96fb0fea1ed402d9345107a1c5a00fd32d266a456a00bc5cf007620cc1e54013801a0004172400fa65a0aba006c045079e004c00b800d001e0b7c06380451279003e0068013008a0f3c7658017095a12ea006c01f0026003c1e7800d00420b7cb8081111072106c1e794e90e3a22ec3764021879e004c007897d001b007c20d832b0002003401081e9188500860078017003e003413f82df02060f3c009811d04ea174446d83ef004209ac89d4021802e344c3f788650fea1ed43f693030092173c00983cf094e128489a80211066363a010c3d124c1003613a827f003e106c00b8d130fda4c0c009800f06560cb41e7800105ce0a8400684a91162079c2c083d109de11fc25b846d05fe1cf438a401fab0a005e1e7800f008a004c793803b000245ec13f82751b06491c88f92b70fda1fbc97d930325ba205c4328dd31c220bd41798017003e02e4150829923d24544adb82ad055610d4434886d08ca48f46ee83d1243d007e9238d83008a3c9c01d800122f63f0467684891b1e19a43c0867f01e603c43f288cd0d1e04141044017879e003c02280131e4e09fc01d8d83000245ec195801705420a648619151066a20bc055805103d25a8200bc3cf001e01140098f2704fe00ec6c192b70fe620d43fa87bd1f82005c16f90c30dda492c91e81032486)))) (q (q (ReplayFast.packedGroup 6 0xe19583d107b606e400f8013000625247f7807900020b9c455811b1cd5004e00083d107b60c4c0fb87e90d96332416d819b115209041548d77000e0a146ce8013035a103461a8c31159e28e409f403380020e9c86284a7217e040c01e402d865a0dcc00c401f80021cac4d240198002003c1ed801f003200a68699109000212b480181030081006600c801f00520cac000800f07b600b408180512d4239aa016c001001e0f441ed8d8304ea011c016803b0882000417382b907b602e474e908100b2106c23f845f000e0114019805b8bc2232c449892110ba4c0c07187b7115e21fc6878605038a1f1202cc4612d0a0e8c42592dd008a03146e98e1107e6038c3e2887e808b00047f8403b8002207a016c00105ce0ae400783db008e0f446c1831f1d3a09d41898ed320fe431c86890d50f2a24ec840824b053200b4846841b0c42555423f845f091a1a143448231092e432a016c001071e0a64003908d05561884adf88b726064b74538952f299a374a00cc001005a0dec00f802906560c7c13a800f0626006416d8103007644248698041894e440201dc00107a2360c365803b008a01640208f7b094e3dd2020c3a3109e3a742a8804080b3000486284a7217d011600086cb0e8e41fc84e90c71ed643541d3893b219e092c345838f08a207342ed861d171a2e3c5ae8867154900ee000910721a2129c87f40198002003c1e8802d003e00a4195831f0626006474e8039806200041bd82a9000e0a1401c803b0083001c21683b90f46214c33487bf01120acc9a2883d10a900f600083d5095a431201cc00105ce3b4c8638f6b21aa0e9c49d8ff9038e129449690cb2e8655046ee83330e0900c60008940805b0f6c007401f85420a5c000800f07a209d4195802905b20b7c1ed801f09de12dc018802d2e46000401c952f2606212c1dc803b9eae12b47bd4039800200ce7fd84ad21c100c60008e9f1da641fc7fc909d218e43447b5908d049603fc018402d800206ca014c32b001e00a401682990bba0c7c173800107b6136c01283130b02162c23e847b2aaa01b44b0823126960332016c029001e0cac18f8313055200b416d83db006500b6014800f06560f6c01640338002136c012858108fa3144066806c805b000402b84db0f9e33ba014c00f06560f6c2c08001001e0a8416f84db004a0c7c189801f0d9611f4036401f800200668019109095a434a007c27d0002003c87e82df217a0b6c85090fb00320a640018051212617a4195802c8033000487d90bd21fa1cac850868b049e43e42b082a904ea420c2f0801f0032314200fc001148222448724017800244141539106802700d4a698b3e801f0004189800f06e609d4196831f000e005c009829901b2420c00f80b900023b647ff816302ce00e48499083055a43e42f090fb2e1600bc23f845f0052436c1e6846900764334af188bf0efe051a014c029112621743fb880d013e0cdc3ae401f8002424c1568001004a3b647ff816721f603641b987db0f86439400f841f0846433487b8065122243f425290ee803f23140a380a5159a10ec55c401380020c7c13a83131832004c84190f91db23dcc2258439219a00f487240138b62004c003800121f6306428f85b1050a007c52080b50c7652fc672401f8a2a534c36c40178002003c3ed831304ea00d40038373210643e487d8ed91ffe5c2c01c87711b25004e1b98a73041e090408982e6801f003c0098017053200bc20d844f087a114c023800121f643dc866801b8e5e22fa00bc0010026003c19582751d3e26d4142847d002e00bc8418ed91ffe3dcc125805f038e0484379800108360f3421b90db21ca0e3c00d4017800e0c4c44f8033005e072cae04013801e001c00f80170002004c0bb86f3007f555402981c316ad004e000847f005e0c4c87d80130076070c8728423125643da01dc00109aa576a00bc0011ee6003c00f89b5005e11fc13a800108be420c87c90fb1ffe005c2f081c709aa0f346ce90db066600a487e885d0e56060a019c03529a62bc200fc00f04ea007c14c80011db2000418f908321f243ec7ff824b00be1784b85803900023ffc87d82e721fa1bcc00090930c42070cbdd90e5012e0e44abd891121dd00be00090bc803f00044da847b0ca63dcc00bc00121f642f47ff8a41038e0212009cb39010a1dc41b18ace801f0004150800d0de60a8474f829705b209d41e680011db200042b0908321f243ec7ff90db214243f4849838f0d1603fc310809b10c500367b980018066007c022801307ba36a413c8199256e1fb496e800107a6005a000c00d0002004c17282e307ba003c0229585083600bc22683e503da54dc2838563004a157200bc00d008a003c0e480011dc23bd41768f1a8027003400b800d008a0a0c0078001002600ec3b787ed0fea4c244288751008a117c234844d2aea3c9c4008ea880770f34009c04500760fb4022803b002600fc006828300020b8c02a837306ea01042b2858908f6018410b4041801a0114009803f00761bbc141848f04b21fb440b800105c60dcc1ba800706b6015400781c90082016c03080bf011e19d417587d92d42016475640618736090c982859f0831016e000800d05c60dd41b983e280830034022800f03923ac47a78f4b1e5e010408a4059885e3cfa01fc03b008a003c21b844b1225) (q (ReplayFast.packedGroup 6 0x4bc962803d004e1404136964311520a4c051402792aa022a00fc001005620741708c190b0213bc221808b13ae0cfc62d852f07d2381461786610afe5004158401597020ba2005c01f00160a6414183db0b1a009c00a943f007a001c40e80bf08ee0d1422e972b0785009e23d847d0065007e005829905060f6c00382e1004e015c130858d003e01bc04140278532015c1708283004a175c04584ef01020a4c401401f807600fc23e8090801726d40058001082601441ed83d10b1a370c066801f004a51e4085401f80a2001c01880be801726d414183db000e0b8400580250bae0914277808b10060c0c38680f90102035c1e8847f0816275a005c28304c2001c05c8e9d004e0604005801f11f60a92013c0fb0a6a2af2008c0010036000c14180070012003c00882850532009c015802907da10149e883ad0bf21b24016802f115202b414780b51c0a00d401b8fd308ba05744ad403799ea25145248173159900d623e847b128a307a016c0010fd200ac3ba82e118320fd40708305043e1e4c2d08e0508de013c29785728053000414c802b05d21f1c0df82850506098400383cd005209b460688a90c9a025c14780b5052600b487c90fb1db2439486d90ef1ee6290430f8601006e032c22f87b900ba4c2427990f6805b09040c58930805303ec55e895326c21dec40a8dcd10be192439793df13d611f458740278002000c008829905060024007820107da10149e885f905d200bc01480250bae0ebcb5685b91b3a0a4c70280271fa611dc22e86af110a05741a681088053000c1418405001e0004314913f16c9004600d80030506002400789b500220fb420293d10bf200a45c080d3019e020417040298002060405c800305060984003801f0eea01446e185d70092310a00fce9d006a038c07b87c1268a4dd4191874d0d7e2c6c1ae93228023000400789b50036000c1418261000e00240298011005603645c080cf0eea0b8401a804f010203ec3dd89528023003c4da80030012004200dc001000e003c00181c9216a007c00d828505323da41ed90a90b82010ca6987fe8037000485a81c9050626d405c83db215236841e890ab003600ac06c8b81005211fc1b5845f1126038c4c6401b800226d41ed90a91b4242dc85382e90826370c223801b216500a6000858112ed004600882e8801300040018009001e138c00e864d07b600a42098e6a805304d41f3828303ae26d200ec003001e0ba2004c001000602540048283080a0e6c9e888590142003c0258073003a370c06884bf0c9a06344a78691019a2e7a00ec00f136a0a4c2eb84108013000c0508095001e012c00e802900020a0c3e38629089e0024bdd8d6702ee5a04b578b648053000c00086290ac202540b083cd21f23b647b98d9121b5007e0018004803b0e6c487801e801f0a5c150800f07ce000c31f801d0052013413b81ef000e16c41ba835b127e023a014c00f0006191a00ec095001f0dd4007804109ce13b4001828304c20d6c1b982a1000e011401185ef0eee0f6c00cc4430032159423b802880330004735802d2d42007423b845d0bd60062022c003001e010427083db00021fec1724041801e000c178403f9d3a00ec23e847706d600a201dd551007602fc01ec0010d961ada01dc0010b8206dc0424029803200fc6e34019adce2dd461c8c3b0a1e2b42007c3730002003c2b0800305060d6c150829700520b7400c83db0002008c003858d007613bc983808f04e642dc84490b91ed242a484c85d90c42093434583108077160423d847d005a00ce00e8216805b000485c85c12152129c6cc401987b6175c00084e9026a058416e856107a2006420d802d02b203041448409111500b601688cf000e0a0c130835b00660d6cb73807f0292266a016c001039242ac43790a880530a840078003050609841ad82e5005a00a41ed80570bae00f401d8501060a0b34181931909de09143c9836b1d3a001c1e8833f0c22046440880dd04420ad401fd345107a0e1a01ec0010de900ee003803986b6023a019c0070e2e5b9c41e8e4900fa311a014c003001e000417284db092a00a2016c2e506d20004014c3db19dd0066000856507c6440c87f90b30dae00a2007c3730002000c314856106ce0a8414b801905ba003c01682450046260c01993070a0243dc2b28fd3087e0154059403380460a0ca9c827307da167c02a9305006311dc10b402d8002000c2b0862905420a5c1b3801905ba003c14196790046007c9838b5b00aa1eac186847d16b601541508367079a0004b5080232cf211ec10b84150b1221ec0f886730e35007e141953904e613dc1f6400f8506058409a812d003e260c00786af0c0e17e403b80b7079a23e2007c00f0053000476d8f7521fe364486e401f826a0a0ca20802116b610dc0304019814200043ba82e50572082a00bc0012199004e00086f2801f115c2b24009889e00fa001c27d0002003c1ed802d0052003c13a802d07a20cb400c832b00660c7c1ed8d830626000c081858105ce011c15c8007002602e468f845f002e00c400f8039083e002201cc0010b02011c05c8d1f08be00e401d8edf1d723b54252849d1dad00ee000908100b6011201cc00121c23fec86b84a5093a436200fc0011da641fc00f90c6802f000400b872b1dbe421c870801f80be016a009c4430071) (ReplayFast.packedGroup 4 0xc401f8cad004d002e00183dd07ca004a004c27f000700241f58003025600341f580030506003c004801109c2139c326800b170204bc15492b911060f6c1a280ef17dd002e00583eb0006003c00488b9000e0a0c130800d002213842738201004619343ac85ef006a1ddc2af81bb01220062008c3eb00061bbc004400d87d60072005c00909da07ba004c3eb00120f9c005400980220034067801b000e0fac00180090252003c005807b04ee29fc0aa8014801b0fac00782a90022006c0038003001204a40df800b00f60f7c13b80151b0621dc0aa8d9d14fe00cc04b800d0eaa005a00dc3eb000618fc00d401187d60042000c00105ed01060008446807f00042e0403b8002195a01bc001093500d60008e6a806700047024031800242a2017c001216500b600090a6805700048574029800242da013c00120f9009600090b8803f0004856401581f62af44a980150172036407a89eb0f92233427a4015957a26d41428239003d0046005809304ee000c0048011127e18fc0038015004a091412384770971007e07d81df15790046000800b07be09dc1f38003001e0b8400882990dfe365200ac0fb157a2b9428789528023000417083df07ce26d46988d411b29002e001800f0012006c008800b0506098400383db07a200544da8285003e))) (q (ReplayFast.packedGroup 3 0x185413c83e500020024171800307ba3cec1b0800d9a8200ea005c911007500160168029004a0b8c174872b094e010447b802f0c3e007c25084870055000600183e500060f74004861700160dd4000800704f20b740028039260e019c184875b0ed6083410e89510075000600183e5001604b4004816105ba0dd41b982a1052e000c1ee83eb03320d6c30b85fd1aae3cec30a8279000e4eac006803b001e1e4c000815b1116035400884cb08e61442008c15303f2103c362400183324e04a6b88ff0d2e1a4c23b856507c600f401b862f0001003e09a812d28824f5401094d70f523204203803d116a1484042400d9202) (q (ReplayFast.packedGroup 2 0xc000801307ba0b8c00880050532001c20986ff0069001e00282990012000c00083dd00160b8a002c0090006185c000800f07d60f74002800701f619a455e86150c1e0b8c2fe82a9022e28f4533803310c227ac356847d0a3e55a4587401384f2000a002c0311b420012008c00100120ba2007c0030c1e) (ReplayFast.packedGroup 0 0x4140800280030024001800100260f7400283e5227e003417140058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37714 : (runProg 6 (evenMask 217) (s37714,get4 s37714 0) p37714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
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
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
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
  intro h32 h42 h44 h82 h84 h86 h88 h90 h100 h104 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7050 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4466,(R Z7722 u122 122),(R u15 Z731 15)⟩,⟨Z1896,Z5674,Z1896,Z1896⟩,⟨Z2658,Z6559,Z2658,Z2658⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3719,(R Z7179 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4733 u72 72),(R Z7833 u44 44),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6688 u44 44) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3895 u72 72),(R Z7288 u82 82),(R u1 Z415 1)⟩,⟨Z1371,(R Z4962 u87 87),Z1371,Z1371⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨(R u63 Z3137 63),Z6818,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z602,Z4120,(R Z7600 u44 44),Z602⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5183,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u104 Z2491 104),Z6298,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3269 63),(R Z6927 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3572,Z7112,(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4512,(R Z7740 u122 122),(R u79 Z753 79)⟩,⟨Z1931,Z5803,Z1931,Z1931⟩,⟨(R u49 Z2707 49),(R Z6584 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3763,(R (R Z7222 u44 44) u82 82),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4765 u72 72) u120 120),Z7849,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2144 42),Z6032,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2971 42),(R Z6714 u82 82),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u42 Z463 42),(R Z3976 u72 72),(R Z7361 u122 122),(R u42 Z463 42)⟩,⟨(R u90 Z1423 90),Z5021,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u42 Z2349 42),(R Z6174 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3182,(R Z6843 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),(R Z4179 u120 120),(R Z7632 u122 122),(R u15 Z622 15)⟩,⟨(R u42 Z1730 42),(R Z5442 u87 87),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2526 113),Z6410,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z6980,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7131,(R u1 Z41 1)⟩,⟨(R u79 Z788 79),Z4632,Z7763,(R u79 Z788 79)⟩,⟨Z1956,(R Z5861 u120 120),Z1956,Z1956⟩,⟨Z2755,Z6614,Z2755,Z2755⟩⟩,⟨⟨Z260,Z3823,(R Z7245 u82 82),Z260⟩,⟨(R Z1257 u26 26),(R Z4840 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2217,Z6066,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6737,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4034 u72 72),(R Z7422 u122 122),(R u15 Z518 15)⟩,⟨(R Z1468 u31 31),Z5056,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u42 Z2365 42),(R (R Z6216 u44 44) u82 82),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3225 u122 122),(R Z6873 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z676,(R Z4338 u87 87),Z7658,Z676⟩,⟨(R u100 Z1799 100),(R Z5494 u87 87),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2544 49),Z6470,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z6999,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7159,(R u1 Z92 1)⟩,⟨Z917,(R Z4700 u120 120),Z7792,Z917⟩,⟨Z1989,Z5960,Z1989,Z1989⟩,⟨Z2806,Z6666,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R (R Z7264 u82 82) u122 122),(R u15 Z305 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4903 u72 72),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u100 Z2276 100),(R Z6104 u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3096 u44 44),Z6769,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z565,Z4076,(R Z7480 u44 44),Z565⟩,⟨Z1510,Z5134,Z1510,Z1510⟩,⟨Z2398,Z6256,Z2398,Z2398⟩,⟨(R u127 Z3252 127),(R Z6896 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R Z4366 u87 87),Z7691,Z708⟩,⟨(R u100 Z1858 100),Z5596,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7029 u44 44),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7058,(R u1 Z7 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4482,(R (R Z7726 u44 44) u122 122),(R (R u15 Z741 15) u31 31)⟩,⟨Z1907,Z5678,Z1907,Z1907⟩,⟨(R (R Z2673 u20 20) u36 36),Z6564,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z175 84),Z3733,(R Z7190 u82 82),(R u84 Z175 84)⟩,⟨(R Z1044 u22 22),(R Z4742 u72 72),Z7837,(R Z1044 u22 22)⟩,⟨(R u42 Z2089 42),Z6014,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u49 Z2920 49),(R Z6698 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3938,(R (R Z7292 u82 82) u122 122),(R u1 Z426 1)⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨Z2327,(R Z6150 u44 44),Z2327,Z2327⟩,⟨Z3149,Z6825,Z3149,Z3149⟩⟩,⟨⟨Z606,Z4144,Z7609,Z606⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5189,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u104 Z2495 104),Z6314,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6941 u44 44),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7117 u122 122),(R u65 Z28 65)⟩,⟨Z758,Z4604,Z7745,Z758⟩,⟨Z1941,(R Z5808 u120 120),Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6590,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R Z7228 u82 82),(R u65 Z226 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4801 u72 72) u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2154 42),Z6038,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z2987 u26 26),Z6721,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z3998 u72 72),(R Z7383 u44 44),(R Z480 u26 26)⟩,⟨Z1430,(R Z5026 u120 120),Z1430,Z1430⟩,⟨(R u42 Z2353 42),(R Z6190 u82 82),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3194,(R Z6847 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4187,(R Z7638 u44 44),(R u15 Z634 15)⟩,⟨(R u100 Z1754 100),(R (R Z5451 u87 87) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2530 113),Z6418,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7135,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4640 u120 120),(R Z7767 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1960,(R Z5870 u120 120),Z1960,Z1960⟩,⟨Z2767,Z6624,Z2767,Z2767⟩⟩,⟨⟨(R Z271 u22 22),Z3829,(R Z7249 u82 82),(R Z271 u22 22)⟩,⟨(R u90 Z1262 90),(R Z4848 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z6744,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4040 u72 72) u120 120),Z7445,(R u15 Z530 15)⟩,⟨Z1479,(R Z5094 u87 87),Z1479,Z1479⟩,⟨Z2377,(R Z6222 u82 82),Z2377,Z2377⟩,⟨(R Z3229 u122 122),(R (R Z6877 u44 44) u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z689,(R Z4350 u87 87),(R Z7673 u44 44),Z689⟩,⟨Z1811,(R Z5498 u87 87),Z1811,Z1811⟩,⟨(R u49 Z2548 49),Z6478,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7005,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R Z7163 u44 44),(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z4712 u120 120),(R Z7803 u44 44),(R Z940 u20 20)⟩,⟨(R u104 Z2004 104),Z5970,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),(R Z6671 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R Z7269 u82 82),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z4912,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u100 Z2286 100),Z6112,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3118 u122 122),Z6782,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z579,Z4088,Z7572,Z579⟩,⟨(R u90 Z1532 90),Z5159,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6264,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6905 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,Z4424,Z7695,Z714⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5623,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7033 u122 122),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7071,(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z4498,Z7730,(R u79 Z745 79)⟩,⟨Z1918,Z5700,Z1918,Z1918⟩,⟨(R u100 Z2687 100),Z6570,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z182 100),Z3739,(R Z7196 u82 82),(R u100 Z182 100)⟩,⟨(R u86 Z1058 86),(R Z4747 u72 72),(R Z7841 u122 122),(R u86 Z1058 86)⟩,⟨(R Z2130 u106 106),Z6022,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3954,Z7344,(R u65 Z441 65)⟩,⟨Z1393,(R Z4988 u120 120),Z1393,Z1393⟩,⟨Z2338,Z6160,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6830,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z613,Z4156,(R Z7622 u122 122),Z613⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5431 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z6328,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),(R Z6970 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,Z7122,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4611 u120 120),Z7755,(R u15 Z762 15)⟩,⟨(R Z1945 u40 40),Z5813,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2733 113),Z6596,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R (R Z7233 u44 44) u82 82),(R u65 Z237 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z4809 u72 72) u87 87),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6050,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u63 Z3024 63),Z6727,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z496,(R Z4014 u72 72),(R Z7390 u44 44),Z496⟩,⟨(R u84 Z1440 84),Z5035,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2357,(R Z6198 u82 82),Z2357,Z2357⟩,⟨Z3198,(R Z6858 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z4320 u87 87),Z7644,(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),(R Z5477 u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2535 113),Z6438,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z6990,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7141,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4676,(R Z7782 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1964 104),Z5915,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z2778 u22 22),(R Z6654 u44 44),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u86 Z283 86),Z3847,(R Z7254 u82 82),(R u86 Z283 86)⟩,⟨(R u90 Z1268 90),(R Z4879 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,(R Z6084 u44 44),Z2236,Z2236⟩,⟨Z3071,(R Z6753 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),(R Z4047 u72 72),Z7451,(R u79 Z544 79)⟩,⟨Z1494,(R Z5100 u87 87),Z1494,Z1494⟩,⟨Z2384,(R (R Z6230 u82 82) u122 122),Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6881,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4355 u87 87),(R Z7680 u44 44),Z693⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5502 u87 87),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2568 113),Z6488,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,Z7013,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,Z7168,(R u65 Z127 65)⟩,⟨(R u84 Z953 84),Z4720,(R Z7810 u44 44),(R u84 Z953 84)⟩,⟨(R u104 Z2010 104),Z5991,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2846 127),(R Z6676 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z354,Z3879,(R Z7279 u82 82),Z354⟩,⟨Z1350,(R Z4918 u120 120),Z1350,Z1350⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨Z3122,Z6791,Z3122,Z3122⟩⟩,⟨⟨(R Z588 u44 44),Z4104,(R Z7587 u122 122),(R Z588 u44 44)⟩,⟨Z1536,Z5163,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6276 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6911 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,Z4448,(R Z7704 u122 122),Z718⟩,⟨Z1873,Z5642,Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z6548,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7037 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R Z7102 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4506,(R Z7736 u44 44),(R u79 Z749 79)⟩,⟨Z1923,(R Z5706 u120 120),Z1923,Z1923⟩,⟨Z2700,Z6579,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z199 1),Z3759,(R Z7215 u82 82),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4753 u72 72) u87 87),(R (R Z7845 u44 44) u122 122),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,(R Z6027 u122 122),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z6710 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3971,(R Z7357 u44 44),(R u65 Z450 65)⟩,⟨Z1404,Z4998,Z1404,Z1404⟩,⟨Z2344,(R Z6166 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6838 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z617,Z4172,(R (R Z7626 u44 44) u122 122),Z617⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5438 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6342,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,Z7126,(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4617,(R Z7759 u44 44),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 Z1952 104),(R Z5832 u120 120),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u113 Z2744 113),Z6608,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3813,(R (R Z7237 u82 82) u122 122),Z247⟩,⟨Z1235,(R Z4829 u72 72),Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z6059,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3036 63),(R Z6731 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4026 u72 72),Z7395,(R Z507 u106 106)⟩,⟨Z1456,Z5052,Z1456,Z1456⟩,⟨(R u42 Z2361 42),(R Z6210 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3211,(R Z6869 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z659 79),(R Z4324 u87 87),Z7649,(R u79 Z659 79)⟩,⟨Z1791,(R Z5482 u87 87),Z1791,Z1791⟩,⟨(R u113 Z2540 113),Z6454,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7148,Z88⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4688,(R Z7787 u44 44),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1968,Z5955,Z1968,Z1968⟩,⟨(R u86 Z2797 86),Z6660,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z293 86),Z3860,(R Z7259 u82 82),(R u86 Z293 86)⟩,⟨(R u90 Z1315 90),(R Z4897 u72 72),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2241,Z6095,Z2241,Z2241⟩,⟨Z3089,(R (R Z6759 u44 44) u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z555 79),(R Z4064 u87 87),(R Z7460 u122 122),(R u79 Z555 79)⟩,⟨Z1499,(R Z5124 u120 120),Z1499,Z1499⟩,⟨Z2394,Z6242,Z2394,Z2394⟩,⟨(R u127 Z3248 127),Z6889,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R Z4361 u87 87),Z7685,Z697⟩,⟨(R u100 Z1853 100),(R (R Z5506 u87 87) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2594,Z6498,Z2594,Z2594⟩,⟨Z3451,Z7023,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3710,(R Z7172 u122 122),Z139⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4726 u120 120),(R Z7814 u122 122),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2058 104),Z5998,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2870,(R Z6682 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3883,(R (R Z7284 u44 44) u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1364 u31 31),(R Z4954 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2313,Z6135,Z2313,Z2313⟩,⟨(R u63 Z3126 63),(R Z6813 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z593,(R Z4112 u120 120),Z7594,Z593⟩,⟨(R u86 Z1546 86),Z5170,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6288,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z6915 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,(R Z4458 u120 120),(R Z7711 u122 122),Z723⟩,⟨Z1886,Z5649,Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z6554,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7043 u82 82),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7051 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4468,(R Z7723 u44 44),(R u15 Z732 15)⟩,⟨Z1897,Z5675,Z1897,Z1897⟩,⟨(R (R Z2670 u20 20) u36 36),Z6560,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3721,(R (R Z7183 u44 44) u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4736 u72 72) u87 87),(R Z7834 u44 44),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u42 Z2084 42),(R Z6010 u44 44),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6690,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3902,(R (R Z7289 u82 82) u122 122),(R u1 Z420 1)⟩,⟨Z1381,(R (R Z4963 u87 87) u120 120),Z1381,Z1381⟩,⟨Z2319,Z6146,Z2319,Z2319⟩,⟨(R u63 Z3138 63),Z6819,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z603,(R Z4130 u87 87),Z7601,Z603⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5186,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2492,Z6310,Z2492,Z2492⟩,⟨(R u63 Z3270 63),Z6928,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7113 u44 44),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4590,Z7742,(R u79 Z754 79)⟩,⟨Z1932,(R Z5804 u120 120),Z1932,Z1932⟩,⟨(R u49 Z2713 49),Z6586,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R Z7223 u82 82),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4766 u72 72),(R Z7850 u122 122),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2145 42),(R Z6034 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2977 42),Z6718,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u42 Z466 42),(R Z3978 u72 72),(R Z7365 u44 44),(R u42 Z466 42)⟩,⟨(R u90 Z1424 90),Z5023,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2350,(R Z6176 u82 82),Z2350,Z2350⟩,⟨Z3186,Z6844,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z630 15),(R Z4180 u120 120),Z7633,(R u15 Z630 15)⟩,⟨(R Z1735 u36 36),(R Z5445 u87 87),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2527 113),Z6412,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z6981 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7132 u44 44),(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4634,Z7764,(R u79 Z791 79)⟩,⟨Z1957,(R Z5863 u120 120),Z1957,Z1957⟩,⟨Z2756,Z6618,Z2756,Z2756⟩⟩,⟨⟨Z262,Z3826,(R Z7246 u82 82),Z262⟩,⟨(R Z1259 u26 26),(R Z4845 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,Z6068,Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6738,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4036 u72 72),(R Z7429 u44 44),(R u15 Z519 15)⟩,⟨(R Z1470 u31 31),(R Z5089 u87 87),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u42 Z2366 42),(R Z6218 u82 82),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R Z3226 u122 122),(R Z6874 u44 44),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z682,(R Z4339 u87 87),(R Z7662 u44 44),Z682⟩,⟨(R u100 Z1800 100),(R Z5495 u87 87),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2545 49),Z6472,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R Z7000 u122 122),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,Z7160,(R u1 Z102 1)⟩,⟨Z934,Z4704,(R Z7793 u122 122),Z934⟩,⟨Z1990,(R Z5962 u82 82),Z1990,Z1990⟩,⟨(R u63 Z2808 63),Z6667,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7266 u82 82),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z4906 u87 87),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u100 Z2277 100),Z6106,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3097 u44 44),Z6770,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z567,Z4085,(R Z7481 u44 44),Z567⟩,⟨(R u32 Z1516 32),(R Z5135 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2399 u106 106),Z6258,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),Z6897,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,(R Z4367 u87 87),(R Z7692 u44 44),Z710⟩,⟨(R u100 Z1860 100),Z5619,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2607 49),Z6535,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R (R Z7030 u44 44) u122 122),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,Z7062,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4484,Z7727,(R u79 Z742 79)⟩,⟨Z1911,Z5679,Z1911,Z1911⟩,⟨(R u100 Z2681 100),(R Z6566 u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3735,(R Z7191 u82 82),(R u100 Z176 100)⟩,⟨(R Z1046 u22 22),(R Z4743 u72 72),Z7838,(R Z1046 u22 22)⟩,⟨Z2099,Z6015,Z2099,Z2099⟩,⟨(R u49 Z2921 49),(R Z6699 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3939,Z7297,(R u65 Z434 65)⟩,⟨Z1389,Z4982,Z1389,Z1389⟩,⟨Z2328,(R Z6152 u44 44),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6827,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z607,Z4153,(R Z7611 u122 122),Z607⟩,⟨Z1659,(R Z5190 u120 120),Z1659,Z1659⟩,⟨(R u104 Z2497 104),Z6316,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6961,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7118,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4606,Z7746,(R u15 Z759 15)⟩,⟨Z1942,Z5810,Z1942,Z1942⟩,⟨(R u113 Z2727 113),Z6591,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R Z7229 u82 82),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z4804 u72 72) u87 87),Z1141,Z1141⟩,⟨(R u42 Z2155 42),Z6040,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4000 u72 72),(R Z7387 u122 122),Z486⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5027,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u42 Z2354 42),(R Z6194 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3195,Z6848,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4188,Z7639,(R u79 Z645 79)⟩,⟨(R Z1763 u106 106),(R Z5452 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),Z6426,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,(R Z6987 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7136 u122 122),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4644,(R Z7768 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1961 104),Z5871,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2775 u22 22),(R Z6626 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3830,(R Z7251 u82 82),(R Z272 u22 22)⟩,⟨(R u90 Z1264 90),(R Z4872 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,Z6079,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6746,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4042 u72 72),(R Z7448 u44 44),(R u15 Z531 15)⟩,⟨Z1482,(R Z5096 u87 87),Z1482,Z1482⟩,⟨Z2378,(R Z6224 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3233 63),Z6878,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,(R Z4352 u87 87),(R Z7677 u122 122),Z690⟩,⟨Z1817,(R Z5499 u87 87),Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6482,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,Z7007,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7164 u44 44),(R u65 Z117 65)⟩,⟨(R Z941 u20 20),Z4714,Z7804,(R Z941 u20 20)⟩,⟨(R u104 Z2006 104),Z5978,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2820 63),(R Z6672 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R Z7270 u82 82),(R u79 Z341 79)⟩,⟨Z1341,Z4913,Z1341,Z1341⟩,⟨Z2287,Z6118,Z2287,Z2287⟩,⟨(R Z3119 u122 122),Z6783,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z582,Z4092,(R Z7573 u44 44),Z582⟩,⟨(R u90 Z1533 90),Z5160,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6270,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6907 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4436,(R Z7696 u122 122),Z715⟩,⟨(R u100 Z1864 100),Z5624,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,Z7034,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,Z7072,(R u1 Z16 1)⟩,⟨(R u79 Z746 79),Z4500,(R Z7731 u122 122),(R u79 Z746 79)⟩,⟨Z1919,(R Z5702 u120 120),Z1919,Z1919⟩,⟨(R u84 Z2688 84),Z6571,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3741,(R (R Z7197 u44 44) u82 82),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u86 Z1059 86),(R (R Z4748 u72 72) u120 120),(R Z7842 u122 122),(R u86 Z1059 86)⟩,⟨(R Z2131 u106 106),Z6023,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6706 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3959,(R Z7348 u44 44),(R u65 Z446 65)⟩,⟨Z1394,Z4990,Z1394,Z1394⟩,⟨Z2340,Z6162,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z6834 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z614,Z4158,(R Z7623 u44 44),Z614⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5434 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6330 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6971,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R Z7123 u44 44),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R Z4612 u120 120),Z7756,(R u15 Z763 15)⟩,⟨(R Z1946 u40 40),(R Z5814 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6598 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z7234 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6051,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u63 Z3025 63),Z6728,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4016 u72 72),(R (R Z7391 u44 44) u122 122),(R u90 Z497 90)⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨Z2358,(R Z6200 u82 82),Z2358,Z2358⟩,⟨Z3199,Z6860,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4321 u87 87),Z7646,(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),(R (R Z5478 u87 87) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2536 113),Z6442,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3353,(R Z6991 u122 122),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7143,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4680,Z7783,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1965 104),(R Z5935 u44 44),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2779 u22 22),(R Z6655 u44 44),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u86 Z290 86),Z3849,(R Z7255 u82 82),(R u86 Z290 86)⟩,⟨(R u90 Z1271 90),(R (R Z4880 u72 72) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2237,Z6086,Z2237,Z2237⟩,⟨Z3080,(R Z6754 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z545 79),(R Z4048 u72 72),(R Z7452 u122 122),(R u79 Z545 79)⟩,⟨Z1495,(R Z5101 u87 87),Z1495,Z1495⟩,⟨Z2388,(R (R Z6231 u82 82) u122 122),Z2388,Z2388⟩,⟨(R u63 Z3241 63),(R Z6882 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4356 u87 87),(R (R Z7681 u44 44) u122 122),Z694⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5503 u87 87) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2570 113),(R Z6490 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,Z7014,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7169 u122 122),(R u65 Z128 65)⟩,⟨(R Z969 u87 87),(R Z4722 u120 120),(R (R Z7811 u44 44) u122 122),(R Z969 u87 87)⟩,⟨Z2015,Z5992,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6678 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z364,Z3880,(R Z7281 u82 82),Z364⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨(R Z3123 u122 122),Z6807,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z589 u44 44),Z4106,Z7588,(R Z589 u44 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5164,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6278,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,Z4452,(R Z7707 u44 44),Z720⟩,⟨Z1874,Z5643,Z1874,Z1874⟩,⟨(R u113 Z2633 113),(R Z6550 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7038 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R Z7106 u122 122),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4508,Z7737,(R u79 Z750 79)⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u49 Z2701 49),Z6580,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R Z7216 u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4756 u72 72),(R Z7846 u44 44),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2141 42),(R Z6028 u122 122),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2958 113),(R Z6711 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3973 u72 72),Z7358,(R u65 Z452 65)⟩,⟨(R u32 Z1413 32),(R Z4999 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2345,(R Z6168 u122 122),Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z6839,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4174,Z7627,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5439 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6344,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z6977 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7127 u122 122),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4618,(R Z7760 u44 44),(R u15 Z767 15)⟩,⟨(R u104 Z1953 104),Z5834,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2745 113),(R Z6610 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3814,(R Z7238 u82 82),Z249⟩,⟨Z1247,(R Z4834 u72 72),Z1247,Z1247⟩,⟨(R Z2211 u44 44),Z6062,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3037 63),Z6732,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R Z4028 u72 72),(R Z7397 u122 122),Z512⟩,⟨Z1464,Z5053,Z1464,Z1464⟩,⟨Z2362,(R Z6212 u82 82),Z2362,Z2362⟩,⟨Z3217,Z6870,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z660 79),(R Z4334 u87 87),Z7650,(R u79 Z660 79)⟩,⟨(R u100 Z1796 100),(R Z5483 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2541,Z6456,Z2541,Z2541⟩,⟨Z3375,(R Z6996 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7149,(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4692,(R Z7788 u44 44),(R (R Z887 u20 20) u22 22)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨(R u86 Z2798 86),Z6662,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R Z295 u72 72),Z3861,(R (R Z7260 u44 44) u82 82),(R Z295 u72 72)⟩,⟨(R u90 Z1317 90),(R Z4899 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u100 Z2273 100),(R Z6098 u122 122),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3092 u44 44),(R Z6760 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4070,Z7465,(R u79 Z556 79)⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨(R Z2395 u106 106),Z6244,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3249 127),Z6890,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4363 u87 87),(R Z7687 u122 122),Z702⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5507 u87 87) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2595 49),Z6504,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7026 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3715,(R Z7173 u82 82),Z141⟩,⟨(R u84 Z1004 84),(R Z4728 u120 120),Z7815,(R u84 Z1004 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6000,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2881 u24 24),(R Z6683 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3884,(R (R Z7285 u44 44) u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1366 u31 31),(R Z4957 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2315,Z6136,Z2315,Z2315⟩,⟨(R u63 Z3127 63),Z6815,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z594,Z4114,Z7595,Z594⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5179,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2477 u44 44),(R Z6290 u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4460 u120 120),(R Z7718 u44 44),(R u15 Z726 15)⟩,⟨Z1892,(R Z5650 u120 120),Z1892,Z1892⟩,⟨Z2645,Z6555,Z2645,Z2645⟩,⟨Z3500,(R Z7044 u82 82),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7052 u82 82) u122 122),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4478,(R Z7724 u44 44),(R u15 Z734 15)⟩,⟨Z1899,Z5676,Z1899,Z1899⟩,⟨(R (R Z2671 u20 20) u36 36),Z6562,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3722,(R Z7185 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z1023,(R Z4738 u72 72),(R Z7835 u44 44),Z1023⟩,⟨(R u42 Z2086 42),(R Z6011 u44 44),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2912,Z6694,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),(R Z3914 u87 87),(R Z7290 u82 82),(R u1 Z423 1)⟩,⟨Z1382,(R Z4964 u87 87),Z1382,Z1382⟩,⟨Z2321,Z6147,Z2321,Z2321⟩,⟨(R u63 Z3139 63),Z6823,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z604,(R Z4132 u87 87),(R Z7607 u44 44),Z604⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5187 u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2493,Z6311,Z2493,Z2493⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6931 u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,Z7114,(R u65 Z26 65)⟩,⟨(R u79 Z755 79),Z4592,(R Z7743 u44 44),(R u79 Z755 79)⟩,⟨Z1933,Z5806,Z1933,Z1933⟩,⟨(R u49 Z2717 49),Z6587,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7226 u82 82) u122 122),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4767 u72 72),(R Z7851 u122 122),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2146 42),(R Z6035 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2979 42),Z6719,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u42 Z472 42),(R Z3980 u72 72),Z7366,(R u42 Z472 42)⟩,⟨(R u84 Z1428 84),Z5024,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2351,(R Z6182 u82 82),Z2351,Z2351⟩,⟨Z3188,Z6845,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z631 15),Z4184,Z7635,(R u15 Z631 15)⟩,⟨(R u100 Z1750 100),(R Z5446 u87 87),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2528 113),Z6414,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z6982,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7133,(R u1 Z43 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4636,(R Z7765 u122 122),(R (R Z810 u72 72) u96 96)⟩,⟨Z1958,Z5865,Z1958,Z1958⟩,⟨Z2764,Z6622,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u22 22),Z3827,(R (R Z7247 u82 82) u122 122),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R Z4846 u72 72) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u127 Z3056 127),Z6742,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4038 u72 72) u120 120),Z7434,(R u15 Z524 15)⟩,⟨(R Z1471 u31 31),(R Z5090 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u42 Z2367 42),(R Z6219 u82 82),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3227,(R Z6875 u44 44),Z3227,Z3227⟩⟩,⟨⟨Z685,(R Z4340 u87 87),Z7663,Z685⟩,⟨Z1808,(R (R Z5496 u87 87) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6474 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,Z7001,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7161,(R u1 Z104 1)⟩,⟨Z935,Z4708,Z7794,Z935⟩,⟨(R Z2001 u40 40),(R Z5964 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),Z6668,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3869,(R (R Z7267 u44 44) u82 82),(R u15 Z309 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z4908,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2278,Z6108,Z2278,Z2278⟩,⟨Z3114,(R Z6774 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z573,Z4086,(R (R Z7482 u44 44) u122 122),Z573⟩,⟨(R (R Z1525 u22 22) u26 26),Z5136,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2400 u106 106),Z6260,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3254 127),Z6898,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,(R Z4368 u87 87),Z7693,Z712⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5621,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2609 49),Z6536,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,Z7031,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R Z7063 u44 44),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4492,Z7728,(R u79 Z743 79)⟩,⟨Z1912,Z5685,Z1912,Z1912⟩,⟨(R u84 Z2682 84),(R Z6567 u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3737,(R Z7192 u82 82),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1048 u22 22),(R Z4745 u72 72),(R Z7839 u122 122),(R Z1048 u22 22)⟩,⟨Z2121,Z6018,Z2121,Z2121⟩,⟨(R u49 Z2927 49),(R Z6700 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3943,(R Z7327 u44 44),(R u65 Z437 65)⟩,⟨Z1390,Z4983,Z1390,Z1390⟩,⟨Z2329,Z6156,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z6828 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z610,Z4154,(R Z7618 u44 44),Z610⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2498 104),Z6318,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3291 127),(R Z6966 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7119,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4608,(R Z7747 u122 122),(R u15 Z760 15)⟩,⟨Z1943,(R Z5811 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2731 113),Z6594,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7230 u82 82),(R u65 Z232 65)⟩,⟨Z1142,(R (R Z4807 u72 72) u87 87),Z1142,Z1142⟩,⟨(R u42 Z2156 42),Z6042,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3019 63),Z6725,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4002 u72 72),(R Z7388 u44 44),(R u90 Z488 90)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5028,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u42 Z2355 42),(R Z6195 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3196,(R Z6851 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R Z4317 u87 87),Z7641,(R u79 Z646 79)⟩,⟨Z1765,(R Z5453 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z6430 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3341,Z6988,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7139,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4646,(R Z7771 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1962 104),(R Z5872 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2776 u22 22),(R Z6627 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3831,(R (R Z7252 u44 44) u82 82),(R Z273 u22 22)⟩,⟨(R u90 Z1265 90),(R Z4874 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,(R Z6082 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6747 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4044 u72 72),Z7449,(R u79 Z539 79)⟩,⟨Z1490,(R Z5098 u87 87),Z1490,Z1490⟩,⟨Z2382,(R Z6226 u82 82),Z2382,Z2382⟩,⟨(R u63 Z3234 63),Z6879,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R Z4353 u87 87),(R Z7678 u44 44),Z691⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5500 u87 87) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2550 49),Z6486,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R Z7011 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7165 u44 44),(R u65 Z118 65)⟩,⟨(R u84 Z951 84),Z4716,(R Z7808 u44 44),(R u84 Z951 84)⟩,⟨(R u104 Z2007 104),Z5982,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),(R Z6674 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,(R (R Z7271 u82 82) u122 122),(R u79 Z344 79)⟩,⟨Z1343,Z4916,Z1343,Z1343⟩,⟨(R u100 Z2288 100),Z6120,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3120 u122 122),Z6785,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z586,Z4098,Z7578,Z586⟩,⟨(R u86 Z1534 86),Z5161,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6272,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6908 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z716,Z4438,(R Z7700 u44 44),Z716⟩,⟨(R u100 Z1868 100),Z5630,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2623 113),Z6546,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R Z7035 u122 122),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R Z7077 u44 44),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),(R Z4502 u120 120),Z7733,(R u79 Z747 79)⟩,⟨Z1920,Z5704,Z1920,Z1920⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6572,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3756,(R Z7199 u82 82),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1075 u87 87),(R Z4749 u72 72),(R Z7843 u44 44),(R Z1075 u87 87)⟩,⟨(R Z2133 u106 106),Z6024,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6707 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3963 u120 120),Z7353,(R u65 Z447 65)⟩,⟨(R u32 Z1400 32),Z4993,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2342,Z6163,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z6835,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z615,Z4160,(R Z7624 u44 44),Z615⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5435 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6336,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z6972,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3602,Z7124,Z35⟩,⟨(R u32 (R u15 Z764 15) 32),Z4615,Z7757,(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1947 u40 40),(R Z5815 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2739 113),(R Z6599 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7235 u82 82),(R u65 Z239 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4811 u72 72) u87 87),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6054,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u63 Z3030 63),Z6729,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4018 u72 72),Z7393,(R u90 Z499 90)⟩,⟨Z1452,Z5050,Z1452,Z1452⟩,⟨(R u42 Z2359 42),(R Z6202 u82 82),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3200,Z6861,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4322 u87 87),(R Z7647 u44 44),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R Z5479 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2537 113),Z6444,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7144 u122 122),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4682 u120 120),Z7785,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1966 104),(R Z5951 u122 122),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u86 Z2788 86),(R Z6656 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z291,Z3854,(R (R Z7256 u82 82) u122 122),Z291⟩,⟨Z1280,(R Z4882 u72 72),Z1280,Z1280⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨Z3082,(R Z6756 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),Z4052,(R Z7456 u44 44),(R u79 Z550 79)⟩,⟨Z1496,Z5118,Z1496,Z1496⟩,⟨Z2389,(R (R Z6232 u82 82) u122 122),Z2389,Z2389⟩,⟨(R u63 Z3244 63),(R Z6883 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R (R Z4358 u87 87) u120 120),Z7683,Z695⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5504 u87 87),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2573 113),(R Z6492 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3436,(R Z7015 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,Z7170,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4723 u120 120),Z7812,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2029,Z5994,Z2029,Z2029⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6679 u44 44),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,(R (R Z7282 u82 82) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z4920,Z1356,Z1356⟩,⟨Z2304,Z6132,Z2304,Z2304⟩,⟨Z3124,Z6808,Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4108,(R Z7592 u44 44),(R Z590 u44 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5168,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6282,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6913 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,Z4454,Z7708,Z721⟩,⟨Z1875,(R Z5647 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2634 113),(R Z6551 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7041 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z7108,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4510,Z7738,(R u79 Z751 79)⟩,⟨Z1929,Z5791,Z1929,Z1929⟩,⟨(R u49 Z2705 49),(R Z6582 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R Z7217 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),(R Z4759 u72 72),(R (R Z7847 u44 44) u122 122),(R u86 Z1110 86)⟩,⟨(R u42 Z2142 42),Z6030,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z2961 u122 122),(R Z6712 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z459,(R Z3974 u72 72),Z7359,Z459⟩,⟨(R (R Z1418 u20 20) u26 26),Z5000,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2347,(R Z6170 u82 82),Z2347,Z2347⟩,⟨Z3175,Z6840,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4176,(R Z7629 u122 122),(R u15 Z619 15)⟩,⟨Z1712,(R (R Z5440 u87 87) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6346 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z6978,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7128,(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4620,(R Z7761 u44 44),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z1954 104),(R Z5857 u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2750,(R Z6611 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z251,Z3816,(R (R Z7243 u44 44) u82 82),Z251⟩,⟨Z1248,(R Z4836 u72 72),Z1248,Z1248⟩,⟨(R Z2212 u44 44),Z6063,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6733,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4030 u72 72),Z7413,(R u15 Z513 15)⟩,⟨Z1465,(R Z5054 u120 120),Z1465,Z1465⟩,⟨Z2363,(R (R Z6214 u44 44) u82 82),Z2363,Z2363⟩,⟨Z3223,Z6871,Z3223,Z3223⟩⟩,⟨⟨Z669,(R Z4336 u87 87),(R Z7651 u122 122),Z669⟩,⟨(R u100 Z1797 100),(R Z5486 u87 87),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2542 49),Z6458,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,Z6997,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7150,(R u1 Z90 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4696,(R Z7789 u44 44),(R (R Z888 u20 20) u26 26)⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u86 Z2799 86),Z6663,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z300,Z3863,(R Z7261 u82 82),Z300⟩,⟨(R u90 Z1320 90),(R Z4900 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2274,(R Z6099 u122 122),Z2274,Z2274⟩,⟨(R Z3094 u44 44),(R Z6761 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4072,(R Z7474 u44 44),(R u79 Z557 79)⟩,⟨(R u32 Z1503 32),Z5126,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2396 u106 106),Z6254,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3250 127),Z6891,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R Z4364 u87 87),Z7688,Z704⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5508 u87 87),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2596 49),Z6510,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,(R Z7027 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z146,Z3716,(R Z7176 u82 82),Z146⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4730,(R Z7816 u122 122),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6006,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6684 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3885,(R (R (R Z7286 u44 44) u82 82) u122 122),Z406⟩,⟨(R Z1367 u31 31),(R Z4960 u87 87),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2316,Z6138,Z2316,Z2316⟩,⟨(R u63 Z3128 63),Z6816,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z595,Z4116,(R Z7596 u122 122),Z595⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5180 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2478 u40 40),(R Z6291 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),Z6922,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4462,Z7719,(R u15 Z727 15)⟩,⟨Z1893,Z5652,Z1893,Z1893⟩,⟨Z2647,Z6556,Z2647,Z2647⟩,⟨Z3501,(R Z7047 u82 82),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z7057,(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4480,(R Z7725 u44 44),(R u15 Z735 15)⟩,⟨Z1906,(R Z5677 u120 120),Z1906,Z1906⟩,⟨(R (R Z2672 u20 20) u36 36),Z6563,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3724,(R (R Z7187 u82 82) u122 122),(R (R Z167 u20 20) u36 36)⟩,⟨Z1038,(R Z4739 u72 72),(R (R Z7836 u44 44) u122 122),Z1038⟩,⟨(R u42 Z2087 42),(R Z6012 u44 44),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u49 Z2917 49),Z6695,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3926,(R (R Z7291 u82 82) u122 122),(R u1 Z424 1)⟩,⟨Z1383,(R Z4965 u87 87),Z1383,Z1383⟩,⟨Z2326,Z6148,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6824 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,Z4140,Z7608,Z605⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5188,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u104 Z2494 104),Z6312,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3272 63),Z6936,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,Z7116,(R u65 Z27 65)⟩,⟨(R u79 Z757 79),Z4600,Z7744,(R u79 Z757 79)⟩,⟨Z1934,Z5807,Z1934,Z1934⟩,⟨(R u49 Z2718 49),Z6588,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R Z7227 u82 82),(R u65 Z225 65)⟩,⟨(R u86 Z1122 86),(R (R Z4800 u72 72) u87 87),(R Z7852 u122 122),(R u86 Z1122 86)⟩,⟨(R u42 Z2153 42),(R Z6036 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u42 Z2982 42),Z6720,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z3992 u72 72) u87 87),Z7368,(R u42 Z474 42)⟩,⟨(R u84 Z1429 84),Z5025,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2352,(R Z6186 u82 82),Z2352,Z2352⟩,⟨Z3190,Z6846,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z632 15),Z4186,Z7637,(R u15 Z632 15)⟩,⟨(R u100 Z1751 100),(R Z5450 u87 87),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2529 113),Z6416,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z6984,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7134,(R u1 Z44 1)⟩,⟨Z811,(R Z4638 u120 120),Z7766,Z811⟩,⟨Z1959,(R Z5869 u120 120),Z1959,Z1959⟩,⟨Z2765,Z6623,Z2765,Z2765⟩⟩,⟨⟨(R Z270 u22 22),Z3828,(R Z7248 u82 82),(R Z270 u22 22)⟩,⟨Z1261,(R Z4847 u72 72),Z1261,Z1261⟩,⟨Z2223,Z6071,Z2223,Z2223⟩,⟨(R u127 Z3057 127),(R Z6743 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4039 u72 72) u120 120),Z7444,(R u15 Z525 15)⟩,⟨(R Z1473 u31 31),(R Z5093 u87 87),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2368,(R Z6220 u82 82),Z2368,Z2368⟩,⟨(R Z3228 u122 122),(R Z6876 u44 44),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z688,(R Z4348 u87 87),Z7665,Z688⟩,⟨Z1809,(R Z5497 u87 87),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R Z6476 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7004 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R Z7162 u122 122),(R u65 Z115 65)⟩,⟨Z936,(R Z4710 u120 120),(R Z7796 u122 122),Z936⟩,⟨(R Z2002 u40 40),Z5968,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),(R Z6670 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3873,(R Z7268 u82 82),(R u15 Z314 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z4909,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u100 Z2285 100),Z6110,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3117,Z6776,Z3117,Z3117⟩⟩,⟨⟨Z576,Z4087,(R Z7485 u122 122),Z576⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5157,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6262,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6899,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z713,Z4422,Z7694,Z713⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5622 u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2610 49),Z6538,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,Z7032,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R Z7067 u122 122),(R u1 Z11 1)⟩,⟨(R u79 Z744 79),Z4496,(R Z7729 u122 122),(R u79 Z744 79)⟩,⟨Z1917,Z5698,Z1917,Z1917⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6568 u122 122),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u84 Z181 84),Z3738,(R Z7194 u82 82),(R u84 Z181 84)⟩,⟨(R u86 Z1057 86),(R Z4746 u72 72),Z7840,(R u86 Z1057 86)⟩,⟨Z2125,Z6019,Z2125,Z2125⟩,⟨(R u49 Z2930 49),Z6702,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3950,(R Z7338 u44 44),(R u65 Z440 65)⟩,⟨Z1392,Z4987,Z1392,Z1392⟩,⟨Z2330,Z6158,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6829,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,Z4155,Z7619,Z612⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5192,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2503,Z6320,Z2503,Z2503⟩,⟨(R u127 Z3293 127),Z6967,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7120,(R u65 Z31 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4610 u120 120),(R Z7754 u44 44),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1944,Z5812,Z1944,Z1944⟩,⟨(R u113 Z2732 113),Z6595,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7232 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z4808 u72 72) u87 87),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6043,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u63 Z3023 63),(R Z6726 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4004 u72 72),(R Z7389 u44 44),(R u90 Z491 90)⟩,⟨(R u90 Z1436 90),Z5034,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2356,(R Z6196 u82 82),Z2356,Z2356⟩,⟨Z3197,Z6852,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),(R Z4319 u87 87),Z7643,(R u79 Z647 79)⟩,⟨Z1782,(R Z5475 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2534 113),Z6434,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z6989,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7140 u44 44),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4648,Z7774,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1963 104),(R Z5887 u82 82),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2777 u22 22),(R Z6628 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u86 Z281 86),Z3832,(R Z7253 u82 82),(R u86 Z281 86)⟩,⟨(R u90 Z1267 90),(R Z4875 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2231,(R Z6083 u44 44),Z2231,Z2231⟩,⟨Z3068,(R Z6752 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),(R Z4046 u72 72),Z7450,(R u79 Z543 79)⟩,⟨Z1491,(R (R Z5099 u87 87) u120 120),Z1491,Z1491⟩,⟨Z2383,(R Z6228 u82 82),Z2383,Z2383⟩,⟨(R u63 Z3237 63),(R Z6880 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R Z4354 u87 87),(R Z7679 u44 44),Z692⟩,⟨(R u100 Z1846 100),(R Z5501 u87 87),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2551 49),Z6487,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,Z7012,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R (R Z7166 u44 44) u122 122),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),Z4718,(R Z7809 u44 44),(R u84 Z952 84)⟩,⟨(R u104 Z2009 104),Z5990,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),(R Z6675 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3878,(R (R Z7278 u44 44) u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1349,Z4917,Z1349,Z1349⟩,⟨(R Z2291 u106 106),Z6124,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3121 u122 122),(R Z6788 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z587 u44 44),Z4100,Z7585,(R Z587 u44 44)⟩,⟨(R u86 Z1535 86),(R Z5162 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6274 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6909 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,Z4440,Z7701,Z717⟩,⟨Z1871,(R Z5640 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6547,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7036 u122 122),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7101,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),(R Z4504 u120 120),Z7735,(R u79 Z748 79)⟩,⟨Z1922,(R Z5705 u120 120),Z1922,Z1922⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6578,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨Z194,Z3758,(R (R Z7201 u82 82) u122 122),Z194⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4750 u72 72),(R Z7844 u44 44),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2134 u106 106),(R Z6026 u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6708 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3966,Z7356,(R u65 Z449 65)⟩,⟨(R u32 Z1401 32),Z4994,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2343,Z6164,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6837,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z616,Z4168,(R Z7625 u44 44),Z616⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5437 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z6974,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,Z7125,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4616,(R Z7758 u122 122),(R u15 Z765 15)⟩,⟨(R u104 Z1951 104),Z5816,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2743 113),(R Z6600 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3810,(R Z7236 u82 82),Z244⟩,⟨(R Z1155 u31 31),(R (R Z4812 u72 72) u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z6730 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4020 u72 72),(R Z7394 u122 122),(R u90 Z502 90)⟩,⟨Z1455,(R Z5051 u120 120),Z1455,Z1455⟩,⟨(R u42 Z2360 42),(R Z6204 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3201,(R Z6862 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R Z4323 u87 87),Z7648,(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z5480 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2538 113),(R Z6446 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,Z6993,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,(R Z7147 u44 44),(R Z87 u82 82)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4684 u120 120),(R Z7786 u122 122),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1967,Z5954,Z1967,Z1967⟩,⟨(R u86 Z2789 86),Z6658,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u86 Z292 86),Z3858,(R Z7257 u82 82),(R u86 Z292 86)⟩,⟨Z1287,(R Z4894 u72 72),Z1287,Z1287⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨Z3086,(R Z6758 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4062 u87 87),Z7457,(R u79 Z551 79)⟩,⟨Z1497,Z5123,Z1497,Z1497⟩,⟨Z2390,Z6234,Z2390,Z2390⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6884 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z696,(R (R Z4360 u87 87) u120 120),(R Z7684 u122 122),Z696⟩,⟨(R u100 Z1852 100),(R Z5505 u87 87),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6494,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3437,(R Z7022 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7171 u122 122),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4724 u120 120),Z7813,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5996,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2860,(R Z6680 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,(R (R Z7283 u44 44) u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R Z4953 u87 87),Z1361,Z1361⟩,⟨Z2312,Z6134,Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z6810,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4110 u120 120),Z7593,(R Z591 u44 44)⟩,⟨(R u90 Z1545 90),(R Z5169 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,Z6286,Z2454,Z2454⟩,⟨Z3264,(R Z6914 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z722,Z4456,Z7710,Z722⟩,⟨Z1885,Z5648,Z1885,Z1885⟩,⟨(R u113 Z2635 113),(R Z6552 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7042 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,Z7110,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4511,Z7739,(R u79 Z752 79)⟩,⟨Z1930,Z5794,Z1930,Z1930⟩,⟨(R u49 Z2706 49),(R Z6583 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3762,(R Z7219 u82 82),(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),(R Z4764 u72 72),(R (R Z7848 u44 44) u122 122),(R u86 Z1112 86)⟩,⟨(R u42 Z2143 42),Z6031,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2968 42),Z6713,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z460,(R Z3975 u72 72),Z7360,Z460⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5001,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2348,(R Z6172 u82 82),Z2348,Z2348⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4178 u120 120),(R Z7631 u122 122),(R u15 Z621 15)⟩,⟨(R u42 Z1729 42),(R Z5441 u87 87),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2525 113),(R Z6348 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,Z6979,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7129,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z4628,(R (R Z7762 u44 44) u122 122),(R u79 Z785 79)⟩,⟨Z1955,(R Z5860 u120 120),Z1955,Z1955⟩,⟨Z2753,(R Z6612 u44 44),Z2753,Z2753⟩⟩,⟨⟨Z258,Z3817,(R Z7244 u82 82),Z258⟩,⟨(R Z1256 u26 26),(R Z4837 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2214 u44 44),Z6064,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6735,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4032 u72 72),(R Z7418 u44 44),(R u15 Z517 15)⟩,⟨Z1466,(R Z5055 u120 120),Z1466,Z1466⟩,⟨Z2364,(R (R Z6215 u44 44) u82 82),Z2364,Z2364⟩,⟨(R Z3224 u122 122),Z6872,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z671,(R Z4337 u87 87),(R Z7655 u44 44),Z671⟩,⟨(R u100 Z1798 100),(R Z5487 u87 87),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2543 49),Z6464,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,Z6998,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R Z7158 u44 44),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4698 u120 120),(R (R Z7790 u44 44) u122 122),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,Z5959,Z1977,Z1977⟩,⟨(R Z2800 u120 120),Z6664,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R Z7262 u82 82),(R u15 Z302 15)⟩,⟨(R u90 Z1326 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2275,(R Z6102 u82 82),Z2275,Z2275⟩,⟨(R Z3095 u44 44),(R (R Z6763 u82 82) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z562,Z4074,(R Z7479 u44 44),Z562⟩,⟨(R u32 Z1504 32),Z5129,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2397 u106 106),Z6255,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),Z6893,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R Z4365 u87 87),Z7689,Z706⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5589,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2597 49),(R Z6514 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7028 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3718,(R Z7178 u82 82),Z152⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4732,(R Z7817 u122 122),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z6007,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6686 u44 44) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7287 u82 82),(R u1 Z414 1)⟩,⟨Z1370,(R Z4961 u87 87),Z1370,Z1370⟩,⟨Z2317,Z6139,Z2317,Z2317⟩,⟨(R u63 Z3136 63),(R Z6817 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z600,Z4118,Z7597,Z600⟩,⟨(R u32 Z1619 32),Z5182,(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6292 u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6923,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4464,Z7720,(R u15 Z728 15)⟩,⟨Z1894,Z5672,Z1894,Z1894⟩,⟨Z2652,Z6558,Z2652,Z2652⟩,⟨Z3503,(R (R Z7048 u44 44) u82 82),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37714 ok37714)
