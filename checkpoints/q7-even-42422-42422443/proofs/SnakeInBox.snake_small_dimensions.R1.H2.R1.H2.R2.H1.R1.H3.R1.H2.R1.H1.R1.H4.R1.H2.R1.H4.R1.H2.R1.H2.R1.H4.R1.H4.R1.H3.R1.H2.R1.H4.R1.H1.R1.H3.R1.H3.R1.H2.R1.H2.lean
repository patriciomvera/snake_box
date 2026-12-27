import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s26598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 112162266251316) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 101164465455116) (lf 129206509478091) (lf 129206509478091)) (lf 7852679251)) (node (node (lf 10268778631) (lf 13087653934) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 9298077846437966217268) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 93466273333284) (lf 1794139) (lf 1794139)) (lf 14020102025499227619388)) (node (node (lf 1187857) (lf 1008916280780783688) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 111063492804644) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990851) (lf 101167015591986) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 3959660571) (lf 6641611576436974796824) (lf 3959660571) (lf 3959660571)) (node (lf 103916332548252) (lf 1062924286098046984) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040943787) (lf 127556637229126) (lf 16040943787) (lf 16040943787)) (lf 3293511))) (node (node (node (lf 1335431) (lf 878285499884830736) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 112162668904506) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980237) (lf 93461307228180) (lf 13758980237) (lf 13758980237)) (lf 13724936101522781798452)) (node (node (lf 5033517067) (lf 14362894422) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 8265060189303468556360) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698520733) (lf 1062952873400696868) (lf 14698520733) (lf 14698520733)) (lf 2105595)) (node (node (lf 3422724115) (lf 1008923977362178134) (lf 3422724115) (lf 3422724115)) (node (lf 8120639541) (lf 12819251250) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 1062947376379822130) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 8043618171440365453450) (lf 9150485864056349065240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 93467615510536) (lf 614467) (lf 614467)) (lf 139104127639757) (lf 3359063))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 123158993305676) (lf 12416508041) (lf 12416508041)) (node (lf 63228026216531) (lf 891810587452260372) (lf 63228026216531) (lf 63228026216531)) (lf 16577650871)) (node (node (lf 9887797105876965343236) (lf 963877534318641198) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834773) (lf 12818743391) (lf 33538661834773) (lf 33538661834773)) (node (lf 778319) (lf 93469628776486) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 1237015) (lf 9150269686876188377104) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 1564740) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076870068535266164902) (lf 891816085010546748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179)) (node (node (lf 12684861581) (lf 117658213859356) (lf 12684861581) (lf 12684861581)) (node (lf 98531217821732469624815622) (lf 1044909887320522760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449960527) (lf 3162467))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 138555109113976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711950551) (lf 13288128532) (lf 16711950551) (lf 16711950551)) (lf 8255266907)) (node (node (lf 3154255887) (lf 927848737836482614) (lf 3154255887) (lf 3154255887)) (node (lf 103366442524850) (lf 1044940126306500620) (lf 103366442524850) (lf 103366442524850)) (node (lf 876647) (lf 129753513033766) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 6641530511643681980440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 1564788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241481) (lf 108857154650180) (lf 15638241481) (lf 15638241481)) (lf 3350935)) (node (node (lf 1564823) (lf 8265060165114212745244) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 747674506507747340) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 3457393)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 1008894837687255184) (lf 123157382692916) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8043708269824413548682) (lf 8560136003903971360780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8255332435)) (node (node (lf 13490004101) (lf 13087703092) (lf 13490004101) (lf 13490004101)) (node (lf 16174669969) (lf 8855337975369133785142) (lf 16174669969) (lf 16174669969)) (node (lf 12765696389844703002650) (lf 11945787428) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16980598973)) (node (node (lf 1224996691971784712) (lf 963882483530252364) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968320663) (lf 12818464804) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315726437) (lf 846774594265645106) (lf 7315726437) (lf 7315726437)) (lf 3227925)) (node (node (lf 3959644171) (lf 7527082313574408159256) (lf 3959644171) (lf 3959644171)) (node (lf 138551150149788) (lf 828737101985251336) (lf 138551150149788) (lf 138551150149788)) (node (lf 9224444023324234301610) (lf 1044943972986585158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821))) (node (node (node (lf 1597579) (lf 878297594512916496) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 136351925076026) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 294932) (lf 1695823) (lf 1695823)) (lf 8121147495)) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 9150666034429723279432) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843357) (lf 129749620391972) (lf 1843357) (lf 1843357)) (lf 2056439)) (node (node (lf 12013723795) (lf 1080983770423492698) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 105015306780722) (lf 101717107974297) (lf 101717107974297)) (node (lf 7449927719) (lf 909828284765208632) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 18143888187405) (lf 8265105198911463276568) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 6936804508817045258248) (lf 55530505183301) (lf 55530505183301)) (lf 139104127590605) (lf 3359067))) (node (node (node (lf 1105927) (lf 918823944382414872) (lf 1105927) (lf 1105927)) (node (lf 127555698213000) (lf 123159127523406) (lf 127555698213000) (lf 127555698213000)) (node (lf 1761367) (lf 97864319909908) (lf 1761367) (lf 1761367)) (lf 13872528070710259515448)) (node (node (lf 112710479093899) (lf 1116999921649516590) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 860285394489851912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 6936804525309719674918) (lf 1827023) (lf 1827023)) (lf 1056881)) (node (node (lf 5838675991) (lf 98965710602256) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 12818743364) (lf 103916399648939) (lf 103916399648939)) (node (lf 62129454227529) (lf 108864268189756) (lf 62129454227529) (lf 62129454227529)) (lf 3506479)) (node (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 891787498513547272) (lf 127008023109831) (lf 127008023109831)) (lf 110620845065368920025317422) (lf 3342691))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 8265069182209072152622) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868569) (lf 671764) (lf 16711868569) (lf 16711868569)) (lf 16980599003)) (node (node (lf 3154239495) (lf 1080971125167358006) (lf 3154239495) (lf 3154239495)) (node (lf 12617973941) (lf 12818350100) (lf 12617973941) (lf 12617973941)) (node (lf 1892581) (lf 97867943788586) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 31338296188937) (lf 9297861658262689251352) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094124085) (lf 12818743378) (lf 4094124085) (lf 4094124085)) (node (lf 9150666052579048063176) (lf 1044946171204288580) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473729)) (node (node (lf 2214830105) (lf 9150512887853136592924) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 1044912086343385100) (lf 13490512009) (lf 13490512009)) (lf 1657395039200723052) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 109963377180726) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 1044912086343778316) (lf 1679437) (lf 1679437)) (lf 16846315699)) (node (node (lf 7379382255801213173892) (lf 13087752250) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32439284441139) (lf 8265105215404137693238) (lf 32439284441139) (lf 32439284441139)) (node (lf 16846119067) (lf 846777889042399268) (lf 16846119067) (lf 16846119067)) (lf 16980484285)) (node (node (lf 88520417976457) (lf 1135019269370642508) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 12819152934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852630117) (lf 1044932977064706098) (lf 7852630117) (lf 7852630117)) (lf 3375385)) (node (node (lf 10537361547) (lf 9150395792063801491480) (lf 10537361547) (lf 10537361547)) (node (lf 175925887434784) (lf 74772293910536) (lf 175925887434784) (lf 175925887434784)) (node (lf 68727060930637) (lf 15570108498) (lf 68727060930637) (lf 68727060930637)) (lf 3408207))) (node (node (node (lf 872488965) (lf 900827137522073616) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 117661166649416) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339913230) (lf 91264028819476) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130803)) (node (node (lf 13624369291) (lf 16644595832) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 9150593986731289870426) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2072781) (lf 13556596772) (lf 2072781) (lf 2072781)) (lf 1958111)) (node (node (lf 15944596496389) (lf 1117015865977405536) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297241) (lf 12819300408) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577798375) (lf 111063023042616) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 10478020867438799962132) (lf 9150666008041444212760) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940559313576148996) (lf 103363220307976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1135039063399416012) (lf 3318163))) (node (node (node (lf 4764852231) (lf 963877532842246168) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380318601250) (lf 136353804124246) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430036119) (lf 1062952873400696852) (lf 14430036119) (lf 14430036119)) (lf 17249018089)) (node (node (lf 112710479093893) (lf 963877534721294388) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 12818907144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1585337444088922144) (lf 8707709970787567370278) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249018097)) (node (node (lf 10268893319) (lf 112159850332176) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 108864469893190) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282196222757368004680) (lf 127555966140476) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359031)) (node (node (lf 1319063) (lf 7527082315773431414812) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 9127477256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16175194287) (lf 3342697))) (node (node (node (lf 40133852209157) (lf 927848736091652124) (lf 40133852209157) (lf 40133852209157)) (node (lf 1360147563759845390) (lf 7379535397975390371892) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 2040009) (lf 127551134302228) (lf 2040009) (lf 2040009)) (lf 16846250171)) (node (node (lf 9731956871) (lf 963877535123947578) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 127556167467028) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876131) (lf 11409063978) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 10268893321) (lf 102264782405656) (lf 10268893321) (lf 10268893321)) (node (lf 4094074909) (lf 630578717038575624) (lf 4094074909) (lf 4094074909)) (node (lf 7315742763) (lf 950340) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 2214797329) (lf 109962840309806) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 9395535884) (lf 50033081294923) (lf 50033081294923)) (lf 16175194349) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 117660831105059) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 127552744914956) (lf 59928551661581) (lf 59928551661581)) (lf 13724936103172250681444)) (node (node (lf 5033271307) (lf 13691805772) (lf 5033271307) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 8043681238323460374586) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101288605) (lf 1062950674377408548) (lf 15101288605) (lf 15101288605)) (lf 1056879)) (node (node (lf 720655664502898824) (lf 1080977173353726030) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 860288695843356722) (lf 3825655833) (lf 3825655833)) (node (lf 7852564517) (lf 111062620389426) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 14698111123) (lf 8264961083723387158552) (lf 14698111123) (lf 14698111123)) (node (lf 175930450837536) (lf 91268592222216) (lf 175930450837536) (lf 175930450837536)) (node (lf 13429788191944845590604) (lf 15838642284) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539279))) (node (node (node (lf 1409392645) (lf 1008913528579162128) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 136352864600136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 93463052107796) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880279)) (node (node (lf 42333143932939) (lf 878301994572759086) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638579237) (lf 9298276037806919712880) (lf 31339638579237) (lf 31339638579237)) (node (lf 1135030266031079580) (lf 950308) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 8658067577)) (node (node (lf 10182836931263069331474) (lf 1135043458626453624) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1116994424628740248) (lf 105015709433912) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16040911015) (lf 129754720993336) (lf 16040911015) (lf 16040911015)) (lf 3260711)) (node (node (lf 12684861595) (lf 102265050841116) (lf 12684861595) (lf 12684861595)) (node (lf 56630151028807) (lf 891787497708224520) (lf 56630151028807) (lf 56630151028807)) (lf 7584211051) (lf 3473761))) (node (node (node (lf 11208302727) (lf 1116999920173121560) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 136354475212896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843415) (lf 5503483924) (lf 1843415) (lf 1843415)) (lf 8389615731)) (node (node (lf 918820095555379338) (lf 1135014320561684532) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524299797) (lf 105012488208392) (lf 64325524299797) (lf 64325524299797)) (node (lf 17248821409) (lf 91267250290726) (lf 17248821409) (lf 17248821409)) (lf 3162371)) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 778322) (lf 138001260109979) (lf 138001260109979)) (node (lf 16175145191) (lf 1044938475428446268) (lf 16175145191) (lf 16175145191)) (lf 3391803)) (node (node (lf 1269903) (lf 9150422815860589019164) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1062924286098554888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911023) (lf 3211631))) (node (node (node (lf 9740205143286557491204) (lf 1080971123422527516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419407) (lf 7600959377255090946100) (lf 11745419407) (lf 11745419407)) (node (lf 15101141145) (lf 1062940778772611108) (lf 15101141145) (lf 15101141145)) (lf 68727732084845)) (node (node (lf 11745222791) (lf 918844288233209928) (lf 11745222791) (lf 11745222791)) (node (lf 11437512781245968597014) (lf 105015708942372) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1892515) (lf 127554758180906) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 12416393353) (lf 123155503644696) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665309) (lf 74769206771720) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846266603) (lf 111063962566726) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 6509830161) (lf 136351119769646) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 747674511742386188) (lf 50033081278475) (lf 50033081278475)) (lf 17248952553) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 113261777895476) (lf 10805780625) (lf 10805780625)) (node (lf 113813212455051) (lf 8560117989505461846028) (lf 113813212455051) (lf 113813212455051)) (lf 7852679219)) (node (node (lf 13490004103) (lf 12080021539) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 8855446060660679245876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 846774590507466788) (lf 67626072694859) (lf 67626072694859)) (lf 14020102025499227553852)) (node (node (lf 18143082815497) (lf 1080973874818842696) (lf 18143082815497) (lf 18143082815497)) (node (lf 100617327796375) (lf 1564708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 103366038880306) (lf 1990819) (lf 1990819)) (lf 3490065)) (node (node (lf 6107144219) (lf 9297942723055982067736) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198964) (lf 74774575480840) (lf 138551150198964) (lf 138551150198964)) (node (lf 16846250187) (lf 129755660517446) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 1597575) (lf 878287698908119056) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 113262180548666) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 97859890610196) (lf 130305886871693) (lf 130305886871693)) (lf 13724936103172250566708)) (node (node (lf 9597722763) (lf 14631329882) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 9150503904843137646664) (lf 102816485367955) (lf 102816485367955)) (node (lf 16980336797) (lf 103361878130724) (lf 16980336797) (lf 16980336797)) (lf 2105591)) (node (node (lf 5570207763) (lf 1080981571400237142) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 105015306502194) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449944167) (lf 846777889579302968) (lf 7449944167) (lf 7449944167)) (lf 3473695)) (node (node (lf 1286173) (lf 9298059816646293913624) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 6936777487219280986120) (lf 680003) (lf 680003)) (lf 139104396091621) (lf 3424599))) (node (node (node (lf 4630814725) (lf 878300893584719896) (lf 4630814725) (lf 4630814725)) (node (lf 1515657) (lf 131955086458956) (lf 1515657) (lf 1515657)) (node (lf 50033618214931) (lf 11945787412) (lf 50033618214931) (lf 50033618214931)) (lf 9150697582724241866934)) (node (node (lf 9887797112474035109892) (lf 981891932828155950) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524299827) (lf 860264503768612872) (lf 64325524299827) (lf 64325524299827)) (node (lf 1843423) (lf 6936777503711955402790) (lf 1843423) (lf 1843423)) (lf 8658034785)) (node (node (lf 1677910035) (lf 85771570872336) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 778308) (lf 67623924949035) (lf 67623924949035)) (node (lf 1908841) (lf 12617023548) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 846764701413228684) (lf 123155772080156) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 118211393167559) (lf 1062924286098440200) (lf 118211393167559) (lf 118211393167559)) (lf 7449960495) (lf 3195235))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 6862999539014284247086) (lf 1433647) (lf 1433647)) (node (lf 15101255833) (lf 108857154650132) (lf 15101255833) (lf 15101255833)) (lf 8255135803)) (node (node (lf 5301739535) (lf 963877534855512118) (lf 5301739535) (lf 5301739535)) (node (lf 103366442524850) (lf 105012756643852) (lf 103366442524850) (lf 103366442524850)) (node (lf 942183) (lf 11141021734) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 950367) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712081641) (lf 1062958370958917700) (lf 16712081641) (lf 16712081641)) (lf 3375425)) (node (node (lf 1564815) (lf 8855355975473992138780) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 846753699786293260) (lf 57729259970569) (lf 57729259970569)) (lf 70926084186217) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 846753703544717324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8255332403)) (node (node (lf 10268844169) (lf 12215148598) (lf 10268844169) (lf 10268844169)) (node (lf 1974417) (lf 9150485880549023481910) (lf 1974417) (lf 1974417)) (node (lf 12765696389844702937114) (lf 1044932977064558628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17249050861)) (node (node (lf 1224996691971768328) (lf 1008918479804039244) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7010591510958326464662) (lf 127556167467044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852597349) (lf 909824986230325298) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 6107127819) (lf 7600869289869380583448) (lf 6107127819) (lf 6107127819)) (node (lf 1564859) (lf 74771354386440) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 127556905664586) (lf 1941613) (lf 1941613)) (lf 3490125))) (node (node (node (lf 1597587) (lf 878300893047848976) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 138550948364346) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028197523471) (lf 127550328438804) (lf 61028197523471) (lf 61028197523471)) (lf 8121147479)) (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 8265123242996786741326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16980385997) (lf 7785185316) (lf 16980385997) (lf 16980385997)) (lf 2056431)) (node (node (lf 12013756563) (lf 1117012567442522202) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 860290895269298232) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986798631) (lf 12348588088) (lf 7986798631) (lf 7986798631)) (lf 3195173)) (node (node (lf 33537319477269) (lf 8265123213309972791320) (lf 33537319477269) (lf 33537319477269)) (node (lf 42336097181701) (lf 101164197019656) (lf 42336097181701) (lf 42336097181701)) (lf 9298240007368016167116) (lf 3391835))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 12348489748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13872528070710259417144)) (node (node (lf 86321394720901) (lf 900827139937992756) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286629) (lf 105012487815176) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843297) (lf 101166210285606) (lf 1843297) (lf 1843297)) (lf 1056865)) (node (node (lf 3691175955) (lf 100065222246416) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648923) (lf 108864469614662) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642313) (lf 8560181066288524214332) (lf 66528037642313) (lf 66528037642313)) (lf 3522863)) (node (node (lf 188431) (lf 7527055294175667142684) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 8707754990291166740488) (lf 118211393151111) (lf 118211393151111)) (lf 16175194347) (lf 3178857))) (node (node (node (lf 13745036271623) (lf 878304192388087836) (lf 13745036271623) (lf 13745036271623)) (node (lf 1360112928808026126) (lf 6863008549512073887796) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1843401) (lf 15570108436) (lf 1843401) (lf 1843401)) (lf 16980598971)) (node (node (lf 5301723143) (lf 1116999922186387510) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1564692) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 801734199945347114) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 10330320810210796666888) (lf 95667712540696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124061) (lf 127556167565416) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 671812) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 2214830097) (lf 9150566931048665137180) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 801717702841630732) (lf 15638012041) (lf 15638012041)) (lf 1657395039200723048) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 107214463729699) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 112162400469046) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 108861046964236) (lf 59928551710789) (lf 59928551710789)) (lf 68727597867123)) (node (node (lf 1138699) (lf 13423108168) (lf 1138699) (lf 1138699)) (node (lf 63225610018867) (lf 9150593966940080570422) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407790235) (lf 12348489764) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609606910140)) (node (node (lf 9731940489) (lf 963883583041880142) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 891817740988891178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 97864320057394) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 12550643867) (lf 7379517368183718068248) (lf 12550643867) (lf 12550643867)) (node (lf 175930450870328) (lf 1062924286098178056) (lf 175930450870328) (lf 175930450870328)) (node (lf 13429788193594314408036) (lf 15838576722) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440975))) (node (node (node (lf 1409359877) (lf 927848735286345744) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 119860189937736) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 11140382740) (lf 131405532717255) (lf 131405532717255)) (lf 16712130791)) (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 9150666047623862812768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1679517) (lf 671780) (lf 1679517) (lf 1679517)) (lf 1958079)) (node (node (lf 29139004497941) (lf 1135030264486920288) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 105015709155384) (lf 12416622745) (lf 12416622745)) (node (lf 15638257863) (lf 8560199078488010473528) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 10478020867438799962124) (lf 95667980976156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940561512599404548) (lf 8560136001704948105224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1135037413930598604) (lf 3375457))) (node (node (node (lf 4765048839) (lf 981891931351760920) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 138552827412566) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650839) (lf 103361878130708) (lf 16577650839) (lf 16577650839)) (lf 17249018041)) (node (node (lf 702640716170477700) (lf 981891933230809140) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 105012487929864) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585337444088922144) (lf 909818389160558630) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249018081)) (node (node (lf 12282175639) (lf 123154966773776) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393243) (lf 1062960575552520266) (lf 138001394393243) (lf 138001394393243)) (node (lf 13282196226605860044872) (lf 129754989428796) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424567)) (node (node (lf 1319055) (lf 8264952078723155656732) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 127552476479496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040943823) (lf 3195245))) (node (node (node (lf 40133852274697) (lf 963877533110681628) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452199) (lf 8264979113515059462196) (lf 11745452199) (lf 11745452199)) (node (lf 1646745) (lf 129750157590548) (lf 1646745) (lf 1646745)) (lf 16846119099)) (node (node (lf 13892722831) (lf 981891933633462330) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 12818743316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 1044928579018194986) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 12416393367) (lf 109961363914776) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 630578719186059272) (lf 8389107765) (lf 8389107765)) (node (lf 7449960491) (lf 129749620506692) (lf 7449960491) (lf 7449960491)) (lf 3195205)) (node (node (lf 270361) (lf 112161863598126) (lf 270361) (lf 270361)) (node (lf 58829174317131) (lf 76973598867468) (lf 58829174317131) (lf 58829174317131)) (lf 16175194345) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 119859854393379) (lf 1597573) (lf 1597573)) (node (lf 1315079680977813508) (lf 136351656640566) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1495254455082893380) (lf 129751768203276) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 112434676557187077582389300)) (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 9150566947541339553850) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794253) (lf 103358656905252) (lf 1794253) (lf 1794253)) (lf 1007727)) (node (node (lf 1204243) (lf 1117005970372755534) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 860290894866645042) (lf 8120639543) (lf 8120639543)) (node (lf 6778560549) (lf 127555295051826) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 12550627467) (lf 8855256894083166552088) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 747672310437429256) (lf 1597507) (lf 1597507)) (lf 13429788193594314358860) (lf 3162451))) (node (node (node (lf 2483134469) (lf 1080971122617221136) (lf 2483134469) (lf 2483134469)) (node (lf 1515687) (lf 138551887888456) (lf 1515687) (lf 1515687)) (node (lf 1071978770998050958) (lf 11408850964) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880247)) (node (node (lf 42333143965709) (lf 900827139535339566) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 105012756471820) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 1062977062656868388) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 10182836929063844724740) (lf 83572547584016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 12819333180) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 12348981304) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 103914654638221) (lf 109961632350236) (lf 103914654638221) (lf 103914654638221)) (node (lf 43435608825863) (lf 909801896486141960) (lf 43435608825863) (lf 43435608825863)) (lf 7584211047) (lf 3490145))) (node (node (node (lf 13355786375) (lf 1135014318682636312) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 138553498501216) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761481) (lf 127550328700948) (lf 1761481) (lf 1761481)) (lf 8389615707)) (node (node (lf 918820095354028164) (lf 878304194132918326) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 105012755857420) (lf 64324987297813) (lf 64324987297813)) (node (lf 843877) (lf 108862791794726) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 12282159239) (lf 7379508356586416799760) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 1826898) (lf 138001260044443) (lf 138001260044443)) (node (lf 16712016103) (lf 1062952873937961020) (lf 16712016103) (lf 16712016103)) (lf 3440955)) (node (node (lf 1564827) (lf 7527172387765978988572) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 8707908112678497615880) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 3285391))) (node (node (node (lf 9740205143287027277830) (lf 1116999920441557020) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 8265042163909842763828) (lf 16040452263) (lf 16040452263)) (node (lf 16711950489) (lf 801734195516096548) (lf 16711950489) (lf 16711950489)) (lf 70926889558125)) (node (node (lf 13892706439) (lf 927851487487967304) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 105015977410596) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 129753781469226) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 828750302635278472) (lf 131951596797976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021045) (lf 801715503818244104) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726091) (lf 909835981883523142) (lf 15906726091) (lf 15906726091)) (lf 3342661)) (node (node (lf 794657) (lf 100067638165556) (lf 794657) (lf 794657)) (node (lf 58829979607051) (lf 6936777489418304241676) (lf 58829979607051) (lf 58829979607051)) (lf 1153054011731837160) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 117659824472116) (lf 15100813465) (lf 15100813465)) (node (lf 120410416439435) (lf 828739305035202572) (lf 120410416439435) (lf 120410416439435)) (lf 7986896979)) (node (node (lf 9731907717) (lf 12080930868) (lf 9731907717) (lf 9731907717)) (node (lf 1433745) (lf 7527109351664846848054) (lf 1433745) (lf 1433745)) (node (lf 67626072629275) (lf 97861098684452) (lf 67626072629275) (lf 67626072629275)) (lf 16980599021)) (node (node (lf 1224988445433233416) (lf 1117002671837872200) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 778276) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 8560136024794692288562) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522833)) (node (node (lf 3959644179) (lf 6715425574329711493144) (lf 3959644179) (lf 3959644179)) (node (lf 1135011022429913244) (lf 747672307484622856) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16846250155) (lf 13288505414) (lf 16846250155) (lf 16846250155)) (lf 3490121))) (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 4563697684) (lf 15906480269) (lf 15906480269)) (lf 2023543)) (node (node (lf 10403029131) (lf 15033720928) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 9298077857433082495048) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843405) (lf 557092) (lf 1843405) (lf 1843405)) (lf 2105583)) (node (node (lf 5570256915) (lf 1117010368419266646) (lf 5570256915) (lf 5570256915)) (node (lf 8120639513) (lf 1044940128856637490) (lf 8120639513) (lf 8120639513)) (node (lf 7047274567) (lf 103366441533496) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 15944730714125) (lf 9150503878454858579992) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 97865662087176) (lf 1630403) (lf 1630403)) (lf 132507057823949) (lf 3490135))) (node (node (node (lf 9463472261) (lf 878301993096364056) (lf 9463472261) (lf 9463472261)) (node (lf 1908921) (lf 136353133035596) (lf 1908921) (lf 1908921)) (node (lf 12470512451469747699730) (lf 1044932977064558612) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2039929)) (node (node (lf 86321394720907) (lf 1008913530592428078) (lf 86321394720907) (lf 86321394720907)) (node (lf 29140480991253) (lf 105012487421960) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 801731997700866086) (lf 1827035) (lf 1827035)) (lf 1056889)) (node (node (lf 1677910023) (lf 7526974222785304559632) (lf 1677910023) (lf 1677910023)) (node (lf 11585104750433446281242) (lf 1826884) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66528037642343) (lf 1044938474622844988) (lf 66528037642343) (lf 66528037642343)) (lf 3326251)) (node (node (lf 270351) (lf 131951865233436) (lf 270351) (lf 270351)) (node (lf 127007486189767) (lf 74774575874056) (lf 127007486189767) (lf 127007486189767)) (lf 7449927727) (lf 3260771))) (node (node (node (lf 13356032135) (lf 878297595318222876) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 7379508373079091216430) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868617) (lf 108859436351508) (lf 16711868617) (lf 16711868617)) (lf 16980599027)) (node (node (lf 3154239499) (lf 981891933365026870) (lf 3154239499) (lf 3154239499)) (node (lf 12349513906) (lf 12818087956) (lf 12349513906) (lf 12349513906)) (node (lf 942187) (lf 1062940778772971558) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 31337759301641) (lf 7526974227183351070744) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 1826932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145161) (lf 108859436351556) (lf 16175145161) (lf 16175145161)) (lf 3408193)) (node (node (lf 8191210140627507527822) (lf 9150503880653881835548) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281687620) (lf 76970377510924) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 13577380161132323242088) (lf 3506545)))) (node (node (node (node (lf 548875) (lf 107212047671312) (lf 548875) (lf 548875)) (node (lf 303139) (lf 136351522422836) (lf 303139) (lf 303139)) (node (lf 8634058123378647646346) (lf 9395798028) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7718199347)) (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (node (lf 16107552912) (lf 9150503894947532996662) (lf 16107552912) (lf 16107552912)) (node (lf 16846119115) (lf 1062947375842476068) (lf 16846119115) (lf 16846119115)) (lf 141304224653501)) (node (node (lf 9731956877) (lf 1080976073842098252) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 129755190755364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258181) (lf 11945934898) (lf 7047258181) (lf 7047258181)) (lf 3293461)) (node (node (lf 6107389979) (lf 8264952076524132401176) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 891787497707962376) (lf 1564855) (lf 1564855)) (node (lf 68726792478797) (lf 129755928952906) (lf 68726792478797) (lf 68726792478797)) (lf 3539277))) (node (node (node (lf 7158066364012550996100) (lf 878301992559493136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 112163608428616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322848423038629232654) (lf 129749620129812) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8121147447)) (node (node (lf 13624270987) (lf 16107724912) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 8265123247394833252438) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101173917) (lf 13288128548) (lf 15101173917) (lf 15101173917)) (lf 2023663)) (node (node (lf 97866870866067) (lf 1135026965952036954) (lf 97866870866067) (lf 97866870866067)) (node (lf 12416639129) (lf 105015709040696) (lf 12416639129) (lf 12416639129)) (node (lf 6912794663) (lf 1044936275599589432) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 33537050976269) (lf 9150593950447406153752) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512800755778) (lf 846751501300236296) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1135039063399416036) (lf 3490139))) (node (node (node (lf 2617319431) (lf 927848735823216664) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 123159664394326) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248573974) (lf 103358656905236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130793)) (node (node (lf 112709673787525) (lf 918841538447507508) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524332597) (lf 891817738707189768) (lf 64325524332597) (lf 64325524332597)) (node (lf 193522637217886) (lf 846767993974652966) (lf 193522637217886) (lf 193522637217886)) (lf 17249050873)) (node (node (lf 5838921751) (lf 102264245534736) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 1044943978019749958) (lf 138001394393267) (lf 138001394393267)) (node (lf 13282196226605860044900) (lf 8707755018878469062716) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162419)) (node (node (lf 10551960966120767406094) (lf 6715425576528734748700) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 127007486173319) (lf 891787500795248648) (lf 127007486173319) (lf 127007486173319)) (lf 16175194343) (lf 3211625))) (node (node (node (lf 40133852209159) (lf 900827138327379996) (lf 40133852209159) (lf 40133852209159)) (node (lf 1360147563759878182) (lf 7379517383576880857140) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 2040033) (lf 15838576660) (lf 2040033) (lf 2040033)) (lf 16846315739)) (node (node (lf 5301985295) (lf 900827140340645946) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 778260) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 101166478721066) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 10330428900450345598996) (lf 98966247473176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107771) (lf 129755190820972) (lf 8389107771) (lf 8389107771)) (node (lf 7449976939) (lf 15570108484) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 270365) (lf 9298275991627431346204) (lf 270365) (lf 270365)) (node (lf 127556839325832) (lf 828739301008506892) (lf 127556839325832) (lf 127556839325832)) (lf 1657395039200706664) (lf 3309941)))) (node (node (node (node (lf 1138821) (lf 107214597963811) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 113261912113206) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 111060070252556) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867109)) (node (node (lf 1812045835) (lf 13423370312) (lf 1812045835) (lf 1812045835)) (node (lf 63225878454323) (lf 9298167919530025418806) (lf 63225878454323) (lf 63225878454323)) (node (lf 1126021967331803290) (lf 101160573141028) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1056891)) (node (node (lf 10805715085) (lf 981897981551394894) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 12819185706) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 108863597101106) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 14698127515) (lf 7527091320773662916632) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253529727008) (lf 74774575611912) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13429734148749317144652) (lf 129757942218856) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 963877532305375248) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 123158724870216) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 1062940778772611092) (lf 113813078204559) (lf 113813078204559)) (lf 16712130775)) (node (node (lf 7453250302387237781643) (lf 16913031292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9298240000213807661152) (lf 1482805) (lf 1482805)) (node (lf 2072733) (lf 15570108452) (lf 2072733) (lf 2072733)) (lf 9445859000902036996286)) (node (node (lf 83417800140907063963435012) (lf 1117024662070427760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 1044940129259290680) (lf 16711622837) (lf 16711622837)) (node (lf 15638257831) (lf 12348702776) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 103914386186381) (lf 98966515908636) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 8707709954294892953608) (lf 1630279) (lf 1630279)) (lf 1135039063399366860) (lf 3408225))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 123159932829786) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116066455) (lf 111055641018388) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315186360)) (node (node (lf 7526974222789667537028) (lf 1008913530995081268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538661720085) (lf 1044940126038065160) (lf 33538661720085) (lf 33538661720085)) (node (lf 2105569) (lf 11140628518) (lf 2105569) (lf 2105569)) (lf 17248952545)) (node (node (lf 14429659287) (lf 131951059927056) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 111063493148746) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860028488) (lf 12617416764) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506487)) (node (node (lf 1564833) (lf 7527091322972686172188) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 129751499767816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943791) (lf 3244397))) (node (node (node (lf 9739988966106397196292) (lf 981891931620196380) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452175) (lf 9297996781644673400884) (lf 11745452175) (lf 11745452175)) (node (lf 2039961) (lf 846767993437601828) (lf 2039961) (lf 2039961)) (lf 9298289549712696230074)) (node (node (lf 11745222795) (lf 1080971125435793466) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 105014769303588) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 108863060230186) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 10805780617) (lf 112160387203096) (lf 10805780617) (lf 10805780617)) (node (lf 8389107741) (lf 76974940848136) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 1062977062656868420) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 6509830169) (lf 113261375242286) (lf 6509830169) (lf 6509830169)) (node (lf 58829979623499) (lf 6936723446222775697420) (lf 58829979623499) (lf 58829979623499)) (lf 16175177961) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 123158389325859) (lf 1138823) (lf 1138823)) (node (lf 1315106070263537698) (lf 138550679928886) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1495254455082893324) (lf 9396191244) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 13724936103172250681396)) (node (node (lf 5033287691) (lf 13826023502) (lf 5033287691) (lf 5033287691)) (node (lf 102816619602099) (lf 9298276008120105762874) (lf 102816619602099) (lf 102816619602099)) (node (lf 2072795) (lf 12616957988) (lf 2072795) (lf 2072795)) (lf 974959)) (node (node (lf 1543675923) (lf 1135020368882270286) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 105015306387506) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906709733) (lf 11946328114) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 14698111115) (lf 9150404799263056248856) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 747672312719130632) (lf 565315) (lf 565315)) (lf 139104396091627) (lf 3277139))) (node (node (node (lf 4630618117) (lf 1116999919636250640) (lf 4630618117) (lf 4630618117)) (node (lf 1368201) (lf 113263388508236) (lf 1368201) (lf 1368201)) (node (lf 1071978770998018190) (lf 93466273333268) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577781975)) (node (node (lf 9887580933094851559428) (lf 918841538044854318) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 12818571300) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 127551134302244) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 10182836931262867980292) (lf 6641512492847125954576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064487979) (lf 105015977869372) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 1044936276405190712) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 10805813389) (lf 112160655638556) (lf 10805813389) (lf 10805813389)) (node (lf 56630687948871) (lf 9127362568) (lf 56630687948871) (lf 56630687948871)) (lf 7584211023) (lf 3514795))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 136355548954736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2040023) (lf 7785185300) (lf 2040023) (lf 2040023)) (lf 8389615675)) (node (node (lf 918820095555379332) (lf 900827140072210486) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103916265447603) (lf 12818939916) (lf 103916265447603) (lf 103916265447603)) (node (lf 876645) (lf 111061815083046) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 14429642887) (lf 7527082309176361648144) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 15570821224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145189) (lf 909835981346619460) (lf 16175145189) (lf 16175145189)) (lf 3506491)) (node (node (lf 1826971) (lf 9150485866255372320796) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 1044909888126124040) (lf 57729259987013) (lf 57729259987013)) (lf 8855513644349823500462) (lf 3375473))) (node (node (node (lf 9740205143287027277828) (lf 1135014318951071772) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452239) (lf 8265060178308352278580) (lf 16040452239) (lf 16040452239)) (node (lf 16711753881) (lf 909820588183601188) (lf 16711753881) (lf 16711753881)) (lf 70926889558077)) (node (node (lf 13892968591) (lf 963880284506996808) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 12818350116) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925315) (lf 11409457194) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 74771354255368) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726059) (lf 909835984165224518) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 10805813401) (lf 102266661453876) (lf 10805813401) (lf 10805813401)) (node (lf 99740291179273090748661770) (lf 6936804511016068513804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1990771) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 119858847760436) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478226456770) (lf 846753700323491852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 7986896947)) (node (node (lf 10268778629) (lf 12080144436) (lf 10268778629) (lf 10268778629)) (node (lf 1974447) (lf 8043618185729653817398) (lf 1974447) (lf 1974447)) (node (lf 12765696389844703002698) (lf 891810587452260388) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 139105067180221)) (node (node (lf 1224996691971784716) (lf 927853686511222860) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418967) (lf 1826852) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876069) (lf 8707709977384637136946) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 6107127827) (lf 7379508360984463310872) (lf 6107127827) (lf 6107127827)) (node (lf 138551150198940) (lf 801715503818375176) (lf 138551150198940) (lf 138551150198940)) (node (lf 15772246187) (lf 8707908146763358076998) (lf 15772246187) (lf 15772246187)) (lf 3162443))) (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 131953878499386) (lf 30239724199943) (lf 30239724199943)) (node (lf 129756131049612) (lf 108856349065236) (lf 129756131049612) (lf 129756131049612)) (lf 8121147507)) (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 9150593976835685220424) (lf 102816619585683) (lf 102816619585683)) (node (lf 2072801) (lf 127550328700964) (lf 2072801) (lf 2072801)) (lf 2105535)) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 12416639157) (lf 1062954527366152242) (lf 12416639157) (lf 12416639157)) (node (lf 7047274535) (lf 846777892800528440) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 33537051025429) (lf 9150512885654113337368) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 801715508247674888) (lf 1663171) (lf 1663171)) (lf 139104396091597) (lf 3539287))) (node (node (node (lf 9396355205) (lf 900827138058944536) (lf 9396355205) (lf 9396355205)) (node (lf 1908873) (lf 138552156323916) (lf 1908873) (lf 1908873)) (node (lf 12470512453668770955282) (lf 1062947375842476052) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 66528306077753)) (node (node (lf 112709673787531) (lf 1080971124630487086) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 105012487553032) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827031) (lf 97867675353126) (lf 1827031) (lf 1827031)) (lf 8657969249)) (node (node (lf 3691192343) (lf 8264843985735028801552) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446215706) (lf 127556167467076) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 66527500755017) (lf 103361878196284) (lf 66527500755017) (lf 66527500755017)) (lf 3359023)) (node (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 108860778528776) (lf 113812943986823) (lf 113812943986823)) (lf 7449731119) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 878300893853155356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 8264952088618760306734) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430052505) (lf 13556596756) (lf 14430052505) (lf 14430052505)) (lf 16980599019)) (node (node (lf 5301723147) (lf 1008913531129298998) (lf 5301723147) (lf 5301723147)) (node (lf 12617949362) (lf 105015306240020) (lf 12617949362) (lf 12617949362)) (node (lf 106994141370981130044981282) (lf 6936777505910978658346) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 31337759285257) (lf 8264843990133075312664) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 127556167467090) (lf 1548349) (lf 1548349)) (node (lf 16712016073) (lf 13556596804) (lf 16712016073) (lf 16712016073)) (lf 3440961)) (node (node (lf 1318945) (lf 9298077833243826683932) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 9395404812) (lf 15638012103) (lf 15638012103)) (lf 1657386792662171752) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 107212852977692) (lf 286739) (lf 286739)) (node (lf 319523) (lf 138550545711156) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 76971317428236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243)) (node (node (lf 13490135177) (lf 12483584058) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 9150512902146787754038) (lf 1466419) (lf 1466419)) (node (lf 14698504347) (lf 97864319909924) (lf 14698504347) (lf 14698504347)) (lf 17249050813)) (node (node (lf 9731956873) (lf 1117004870861127756) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 12818743332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258149) (lf 97862038356018) (lf 7047258149) (lf 7047258149)) (lf 3326229)) (node (node (lf 10537361555) (lf 8855247886883911794712) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 9127100424) (lf 1564847) (lf 1564847)) (node (lf 62129722662989) (lf 13556940874) (lf 62129722662989) (lf 62129722662989)) (lf 3359055))) (node (node (node (lf 1089541) (lf 878304191582781456) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 113263120072776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 7784923156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986667575)) (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 9298167937122211463254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980385949) (lf 108859436351524) (lf 16980385949) (lf 16980385949)) (lf 2023615)) (node (node (lf 15944596496403) (lf 1080987068958376032) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622839) (lf 891817741928415288) (lf 16711622839) (lf 16711622839)) (node (lf 16040927463) (lf 108863999754296) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 10477894764999764770828) (lf 9298167903037351002136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681079912863791333380) (lf 7305757404690416893960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080994218402152652) (lf 3539291))) (node (node (node (lf 4764803079) (lf 963859940656201752) (lf 4764803079) (lf 4764803079)) (node (lf 10994520702000933650442) (lf 131955757547606) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16577650887) (lf 12616957972) (lf 16577650887) (lf 16577650887)) (lf 16712130745)) (node (node (lf 112710479126669) (lf 927848737702264884) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 909832137216704520) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585337444088922144) (lf 103365233573926) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 17249050865)) (node (node (lf 10268893331) (lf 109960827043856) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 1062958376529264710) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282160193960349040712) (lf 111063291478076) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277107)) (node (node (lf 1319067) (lf 7379508363183486566428) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 111059801817096) (lf 127008023044231) (lf 127008023044231)) (lf 16175194319) (lf 3309929))) (node (node (node (lf 13745036271621) (lf 918841536836894748) (lf 13745036271621) (lf 13745036271621)) (node (lf 1360147563759878158) (lf 9150404814656219037748) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1843353) (lf 950292) (lf 1843353) (lf 1843353)) (lf 16846315707)) (node (node (lf 9731956875) (lf 927848738104918074) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 1826836) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876163) (lf 103365502009386) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 10330428900450345598984) (lf 100065759117336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 630578715964833800) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 15838576708) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 6509830173) (lf 98967723868206) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 846753699786424332) (lf 1663051) (lf 1663051)) (lf 132507192107241) (lf 3342709)))) (node (node (node (node (lf 1204357) (lf 112163272884259) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 123157516910646) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 9395912716) (lf 59928551710733) (lf 59928551710733)) (lf 68727597867061)) (node (node (lf 2885787659) (lf 13691543628) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 9150666024534118629430) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843419) (lf 1044936275599491108) (lf 1843419) (lf 1843419)) (lf 1056887)) (node (node (lf 10805715081) (lf 1008919579315667022) (lf 10805715081) (lf 10805715081)) (node (lf 3825655861) (lf 105014769909802) (lf 3825655861) (lf 3825655861)) (node (lf 7852564549) (lf 891810590539431986) (lf 7852564549) (lf 7852564549)) (lf 3522841)) (node (node (lf 12550627475) (lf 7600878297068635340824) (lf 12550627475) (lf 12550627475)) (node (lf 175930450870304) (lf 747672309497905160) (lf 175930450870304) (lf 175930450870304)) (node (lf 13429788193594314408012) (lf 15570206824) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490127))) (node (node (node (lf 4630585349) (lf 981891930814890000) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 131954818023496) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 801734195516096532) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130743)) (node (node (lf 1155085) (lf 878300895061114926) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 9298276029010826690656) (lf 33538930286643) (lf 33538930286643)) (node (lf 16980222109) (lf 15838576676) (lf 16980222109) (lf 16980222109)) (lf 2105473)) (node (node (lf 10182728842672787832836) (lf 1135039060579942512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 1062954527768805432) (lf 16711622809) (lf 16711622809)) (node (lf 16040911047) (lf 127555697705016) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 10537361549) (lf 100066027552796) (lf 10537361549) (lf 10537361549)) (node (lf 47834058006599) (lf 846751504521461768) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 3440993))) (node (node (node (lf 10134560903) (lf 1080971123154092056) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 131956428636256) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553853078) (lf 557076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056315)) (node (node (lf 918813498284261508) (lf 1080971125033140276) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299813) (lf 1062954524547579912) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843361) (lf 1044926379994939430) (lf 1843361) (lf 1843361)) (lf 1157563659344281824)) (node (node (lf 12282159251) (lf 136349106503696) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1564754) (lf 138001260109995) (lf 138001260109995)) (node (lf 136905372803303) (lf 8707908141265799938108) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 1269911) (lf 7379535384781250838556) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 9127755784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 3342701))) (node (node (node (lf 9740205138888510980100) (lf 1008913529384468508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 7527172400960118521908) (lf 16040452267) (lf 16040452267)) (node (lf 16711950537) (lf 11140382756) (lf 16711950537) (lf 16711950537)) (lf 2072701)) (node (node (lf 13892706443) (lf 1116999922454822970) (lf 13892706443) (lf 13892706443)) (node (lf 11437512781245968695318) (lf 105015306240036) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892547) (lf 111062083518506) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 12416458905) (lf 113259898847256) (lf 12416458905) (lf 12416458905)) (node (lf 11658900734477227950108) (lf 8559919828922833928200) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040960235) (lf 127551134302276) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 270353) (lf 123156980039726) (lf 270353) (lf 270353)) (node (lf 58829979639883) (lf 91268860657676) (lf 58829979639883) (lf 58829979639883)) (lf 17248952557) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 136352529055779) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 109963645616186) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480331) (lf 91262015537172) (lf 15906480331) (lf 15906480331)) (lf 13724918087124272316468)) (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (node (lf 100617462112403) (lf 7896125307828606435400) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794205) (lf 1044938474622779428) (lf 1794205) (lf 1794205)) (lf 14093889000144529899614)) (node (node (lf 1812111379) (lf 981902379597906006) (lf 1812111379) (lf 1812111379)) (node (lf 3825639449) (lf 891817741525762098) (lf 3825639449) (lf 3825639449)) (node (lf 15839592677) (lf 1044932977870307378) (lf 15839592677) (lf 15839592677)) (lf 3408159)) (node (node (lf 14698373275) (lf 9297996766251510611992) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 765686708007419912) (lf 581699) (lf 581699)) (lf 132507057873101) (lf 3342675))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (node (lf 1908903) (lf 117661435084876) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 97861098684436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943)) (node (node (lf 81000833945388945089052676) (lf 927848737299611694) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538661834789) (lf 127556167467103) (lf 33538661834789) (lf 33538661834789)) (node (lf 778327) (lf 129750157590564) (lf 778327) (lf 778327)) (lf 1056893)) (node (node (lf 10182836931263069331460) (lf 8264825971336519286800) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064487963) (lf 108864469516356) (lf 33539064487963) (lf 33539064487963)) (node (lf 15503777959) (lf 1062950674914705464) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 12684894365) (lf 113260167282716) (lf 12684894365) (lf 12684894365)) (node (lf 98531217785703672605851654) (lf 74772294172680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584210991) (lf 3539297))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 138554572243056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761433) (lf 909835981346619412) (lf 1761433) (lf 1761433)) (lf 8255332443)) (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 103366442524850) (lf 105012756365324) (lf 103366442524850) (lf 103366442524850)) (node (lf 942181) (lf 127554489745446) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 14429905047) (lf 85772107743256) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 15839256684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712016101) (lf 13288128580) (lf 16712016101) (lf 16712016101)) (lf 3244349)) (node (node (lf 1237135) (lf 7896125283639350624284) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 76968230027276) (lf 40136939708425) (lf 40136939708425)) (lf 1974385) (lf 3441009))) (node (node (node (lf 9731907719) (lf 11678277678) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 8855355988668131672116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1117015867253129368) (lf 11408850980) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 68727329366077)) (node (node (lf 7600842263877932630150) (lf 981894683016511560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 108864469516324) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 6936804531906789441586) (lf 1925283) (lf 1925283)) (lf 3440913)) (node (node (lf 1946378251) (lf 138548666662936) (lf 1946378251) (lf 1946378251)) (node (lf 139100905971869) (lf 9126969352) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943819) (lf 13288226886) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 10805813393) (lf 109963242962996) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 828739301813977100) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7986913395) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p26598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1640387c48dcf201c37347a9900e1ea23d0c8070f411e3e403878e8eaf201c3ab4751900e1d423e4c7db0fd51d7e3f8875e8def1fc437b45c98ffe17223e0c7fd0f811b663fe86d88f371ff43cd469f90121a7a3e3c80b0d3d1f16402869e8b931f642e444e78f8a139a3e1c7c309cd1f063e084e68e4f1f2427347258f8e139a0e6c72503991c8e39181cc8e431c9c0e6471d8e420732373c71d0399004637380108dc71b8c00846dd8dba004236cc6d90021122625e8488889712fc225444d897e1132216c4c1085910c6260843087ff0e841ff44478746111a266c4bb0999398e10b8e629cef07ec2674e578716395a722c38b1c8939d60fc84d09bf71b2c6fd40a18aea028270ac3a71c29380e1d38e029bbb0e746ee4df18a2a37c260dc3a718350a0e1c78282887f132421f4259842e096212ec21704b9096e10b825a881f0e9c2074409874e1022203c3a7080d10e62648438886f132421b443d899210f2186c38d06190c461c6831086270e34189436587160d921afc38b06bd0d761c5835c8473085411c425f842e097a155c21905550abe10c82ae87af0e941eb4457898e115a185c38d06150c3e1c6830e8567086415942ad84320ab2158c2190561098610b826087b30e941ec43d5874a0f521e8c3a507a10f4e1d283d288170e9c205440d874e103224ac4c5092939761d28e5c9c7b085c71e4ddf871a377a739c7b70e271fdc389471f8e3e0732738c0410761325664a8041024604f4737ce3307611e963de87a48ea71fdc3a94e6d8326070a735c61f1cd30ec4733c7790fd939960908e4e9cc709d4055825c9cc31c343f6453d8a7a14d432a4e5f8b3a168c2824e5d80ca14fc1ec40f981f203d401643b1873a0ec2267c4bb0d96133a72dc1fb1c993966101817a9caf19ac1af44d38976134a72ac38d02a60c2a729c7b70feb1fdc3fa4e5184e6096a727c39d008204ec71983b0945328a44e34e4d89761b2c2678dfd072d28a61b58a2886c30e2c1b04e4b839e075c0bd47458ec21d12724c2b3005a095c0cd83628a7314f429c86b48533084c14c4e4783fa05ea722c66b06c1390e03c87878f9e1bbe3d886ee8e8f1e1c3a34e4181c209c21b1c38b06c538fe1c5866b06c538f62c380b304bd1a0635c86170d0138ee2868550849f084404b824e94df17642ea8504933b084404b825493230f8c28683b0930b26744c28319064a29ba4c2c99d13220c6c4c24e39807a0eca050c211014209521d9c51307651de63d887789c6f048c01f82db1bb2374409d470d8f621c3271ac5f90be61ad2719c77b0e1f1d843874e3189e613d433a4e2f89d613b433a4e2d8b7e03841374e2b8d7e0e52268c4bb0d8e1342714c5110cfe1662713c5150ae2084404b8df104a61cfc3944e258142094a3a6c7fd0e99388e520859114b538861018e1f81e6046270ece1d1ade145c6cc4e1d8a22144c6b84e1b8dda1dca70cc037075d385e1d2805f01fa0f6270ac0a9081105662638159005a063c0f24e13900e1d1a708c1d503c604620d7c4bb09a206bc3da871990061c62707c6c7097616f42188e0d8bd636363c3878e81bb199c332850481b3036400a80dc983702a42054c15982a35bc7028d66982b305420a8413183530566c68419182919b62c1840b080e009c33685049c172ef4704cbd508262f3a703c1830915381620b8413181910ee26480fd0875380e054840c9c032ef45ea841916e937fe28e857b0b5d37f63b587bb8f7a1eea6fdc1fb073137e6331818d0689172e1c586710b961ad26fbc4c5071619cc35a4df58592048409e42218a1e08826e2c0770f9b1cac376c7ff0dd91b7e3b986df0f9a37126f9c7d50e590eb61ce83ac9be3083401d82229bdf15bc2ca4ded808a044c06b4deb841a0b5c1114de9873a0eca6f3c5710b2937961d785991bc71dd43eac7f10fa904460dd811101a51b963bc86e51bc31cc46cf46e18dc21fac3104ddf8c82057c187421f807a084428d821e9bbb145c02083b29bb7048c09e4dd98a320b6c1114dd783de0734267871d100e1eca6eac3a30c02048c2234dd3827a3746397870b8fb61c2a6e7c1490c5605bc6e6c64b1b971c543de87f89b93029c0694dc78c9a194435a459b874e371a2cbc59b09ba165a6e3c5870166102a6e2c4e30aa136f6053827304b936ee2938dbd0aa21cd66dd87348877176c21d4dc38992176c21f4dc182a60ca40bd473d899210ea374c6e90e7936fe39d87818f621e023eec69f0bd620143c3c8070fb91df63fe87868db71b6c3be4dbd800a0004293822c9b771ff43e54c7d8ae215bc63e473f8ffa1cfa6dcc15503c91e76370879c9b6f14941df4db58dbe1f323a7c6e10e9d1cde3ff87369b671cdc3ff87409b631ff439a4daf8a4e1542380c10b0b6b1ee40aec7e30e0105660ac815d005916c62da84eb0b6136b60ad8157005936ae0a8814f005936a607081089b4f01fc042802c933b0c8418b831f1339369617d83389b3f083410f4b71842a13d41548238856f2dc415b8d9e9b472fec5f782c71815367e6cf8ca30572342215bc2cd056e0b2c6474da18d4e1a840c983609b3f0af41688c829a4f324467f82c71a4d367618f832110b12dc66808c93057e349202ec05d00c207925b7cb7116de00c401a8bde96df2dc45bc803b16dd2dc60198039007e2dc26cdc1fb0729) (q (ReplayFast.packedGroup 6 0xe7c36d87c10fc615d42b8842908162d4a7e7cee50a9d3f362b887c09d2308fc5884a8d934a0c6454647559eb23a443aa4fcb824618042224fc98a1e3b9c11047cd8f9a367a7e3c6e30e613f161c6838f1f8714fc03282389f8315ec7014fbf8122007406a4fbd8e66088a7ddc0991f731cc437c80c29f6f016c1eb4fb183463ec27dac72f0f92186a7d9c57b0b553ec633b83869f5f1f542c94fad87160e3c7ce4fab8632286a7d4c38b071e3b627d3c13b1cc2187a7d2c09701853e8e37b872c9f43161c1304f9f87160e0a7cec0a704b13e6e32283389f330f842928f97809e0f027cac03f027637466e882229f270f742928e3a9f2314cc1eb41278c1a049c2224f8f94da0c644c34f8d84463e2e30f8f898f921cba7c3c3731c553e1632e87c49f071d443b14eb38d9207dc7594f8180861b941d64ee98c223ba27bfc65d0d053df66258d3b05b6324a7bdc03f04353de605d81eb03653bb60768eec89cf1e742734f778c5605242264f75815a028c2134f2183f2038c79084d29ee700d428c82d11ee301e438ac7cd04451c4631581490d8607d40b687110e2a1e843fc844d0c960ed47b7c54307d93db607780f100593a4e74983989ed7060432e83449ed318fc1894f678d963d9277fc1f91dfd3d960fc84d29ec70524315844a9ec31ccc3934f5f851e0b9a7aecdad005a0a7c1874f5b9c46295a7a8c31d1ea13d6618e81470c5a0be27abc15f08ad3d560fa816e9ea718ac3244f51828e3d2a0c7c18f03853d3e2c88a609e9b25fc2c8897a9e971b0c739c1f51ce53d260c9837903853d1e0f983730d7e0c7c1ca4ed58d7e196c76a4f458716064c0f24f0581f6173c7824f4383260d8a5b8c0731ded0c0e5b883029e8308c41414f0f84ba174c7874f3f8bb603f421e4ed3829a3b4a79ec56904913cee0538f389e2b3c541d74f398afa097277ac37d1de93a3e0fd8e8e9e6f076473183629e6b16d40834f338e46041a764c1f91d920422798c04501a53cbe026822e9e5b01cc0b74f2b8b0a097a794c13303d206c2793c65b0d053c9638a87549e333c640d84f2382ae0c2a790c42f1e3f1e543dc4ed38c5e0bda3c9ced30f253c7639087989e3739ac0844f198e361d7278bc6fb0ef53c562a88f139b6a1dca775c38b1dd5386670c84d29e231d9c1cc4f0f8b0e1cf2786c53b07ad3c2e709826c9e130a2c2d84f078f461eda76dcedb085d3c161e3843c8f571eac3da4f03872e06cc780c71b0ed53bfe07181069dfb3b2c1d84efb8f421ecc269460f8c1e190a0acc0cb02b13be60c7819100593bde0a3816e86070c0c157472382ba1c8a3c8c7ab0f213bd60c98e3e9de7166437d87d69de318e435a4eef87e23bb62e3842e9dd719bc1b08ee98c1e1ad2137c5c704dd3b9e2a88ee59b6a1caa771c03d01853b8633883629dbf1b6439482229dbb06041b581b29d4b0dd47524edb9cd6041a74bc3751d2d3b662be825a9b73131c6dc4ed78d7e3b561cb86830fb21d92769c7a308991bd66da86f49d9b07ec7664ed183f201cc739c4d31ce605ba758c5bf1d613b3e6da87d29d9b0d9c7264eb18d923ac2765c7330ef53b262da84d29d8f077c0bd4ec58cc60fc42454ec3872a3a040b74ec19b5a0c4275fc0ed08613af633984949d770edc75cc62f029a113275bc153061d3a2e2de8e8a9d6b0384759c3971d26041a758ce991d5f1f9c2f44ead854e0c2a755c15306213aa612e83649d4f05240b74ea58d7e0e5a751c5bd085d3a8629f83d69d3f076408c4e9d8cb6122a741c5151be21ebe6f985988e2f3a0c2f445ed8e2e1eba2f3c5ed0d32179a74dc1ef09a53a660f68e949d2f07bc7264e958d920e5a749c7030ed53a463dd84d29d1f1b2c1cb4e8d803a097a745c0e3085d3a263ed85ea9d0f02a406d4e858b7a0edc21847e78eda1f9a741ce7b09a53a0638a876a9cff0fc41db8d789cfb037c0844e7b8f761f9273cc705021139ae3c786fc9ca3171c1384e498e1e1c9a71cc1090e0a17aa71bc79d0eed122632d84889c4b10546524e198fb21ed2703ce751beb16d40844deb8ef21c923a2c7450e4d379605580b30e79015e02a805703c9376637187248e031c0473a4dd7839a1f1a382c7050fcd36f62e7843c9b6f145c7354da98b9e17ea4c8c65b0fd5202e07181089013086472448078976375a402c39d1bc906be0f781ae9007106471c4801806e26423ffc2151ca11ff61068e3687670e741d947f7873a38623f8c5751c491fae25e8e068fc70e7c6db47e1807e37623dec5191bd50886106822082230114088466d874e19b23d8c0411be91eb610b8dbc8437083410d42518422094212ac21104a9094e10882528edf07dc6d443c1873e0f02117c20f045d08ae107822a845b083c1164229841e08a21fec3a107f90876106821c84470834111429b84260a6a14bc213052d0ebe1ce83ae888b0e8c22243bf873e0efa245c4bd091510be260842e890f12f424347218ede1c823b6c76f0ed91d2e3b7874a8e2f1dbc38b47058ede1c120e6c7bd03991c6e3de871a8f171ef43c547978f7a1e5a3c2c7bd0f591c0e3de87028ec31ef43c247158f7a1c52008c76100211cce3b087328df71d8437d46f18ec21bc2371c7b10dc51be63d886f88fb71f8c3f047958fc61e523d1c7f70f451f6640188008f57200c3d5478990061e223acc8030eb1) (ReplayFast.packedGroup 6 0x68c588c41101b12c2e0228fbe96130b3c59c4ac39bd2378c2ca47f995d601643fc81011682010c2f682cf04461cc4397870d0dde1f245848ac3161601640218101059e088c39886ef1612044c56c4b0d802e009406d4b0b82262b4c091860115c304ec192861e958701640218101059e088c39886ef16122b841238ac28ff32d042f6804315d62d845ab82db04461ca43cd8123013a180425f8444813b0b6c111860102460e8c02c820f0e521cc4397879b0e1a1f2422284471bb604ec30f86210c56052432d818303d21ae43258dcf0ff201343c281cd0db202742454b09809a059c03a4add9f7a1fba2fec4ed09f616ca2f6caeb1682010c1ce80590a4e083c58582210e521cc4397870d0ef21f242fe8ddd10022d5c3cd81230c02376c09d87c1088a111c30f862103d205241fa865b0fd6191c2f6816e8bfb2b742fe8fad162917f6021822116d21cc43bc870d073a0164293838b071a048c09e8de91002068c20885fd0566005c01280d502262b422fec5fd16112c2e5a0804300b2149c1c5838d071e0ad416d82ab055a046c01285fd09f609845718b1716d2367c584c39d00b2083c39487310f361f043bc84470ae215d46f4848116da2d542088fc09603087457fcdf30b291f5e2ca8fd10fad2b261c7828c878301dc3c3854e80b32c4411e8b0116822c445818aff0a1e01642088fc515920ebc3bd873316222c045818aff0a1e3a441e0822096032c4411e8b03006a2b4257fce9116b92bf628a80351b3d2bee292854e95f30c644a54059962208fc02c4af782462da257ace1b07612bc6322861e95af0b441114acd806e0ec470d80768e4b1e043924acb8dc21dfa3a2c5750e8a0282564c3dd07c62b32542c4f30b65016602c82938526143c2868afc85272d1c28d8b0a80b32c441e08b0300b20a4c5a342958ea61c72149c0431f8a2d3411187310ef208f456a83df0761090627985aa80b32c44581829307820a54542839d0086088c398877910020a4c1e08b030086088c3958db51f8a0e341c78fdf15920164120823909d213cc56585df0b5d2b2e2a6854f0c8e0f745974ac98086088c39887791f8a2b341ee83b0950b2c445428ac904452a165888fc5167e14943958db5150a15342a7864707c22cb41208aca950b1cac6da8b111f8a2cfc292838d071e177c542855107c22b2c02c8239159f13a427985ae950b2a14588429596223f1414a8b1116060f0458f8b48959300d47f14abd9b9605b230cc0431592088a305c04f00f10f0615a8fdd07822af45a443c1856a3f747e2838d07822c2c57f8af707ba182c57c8241158e00dc0278b0f0c060b0c57d8f9f0cee0ec43bd87770de21f2403c86190c1b058c7cd460b857a2c3a1e0c2b5159e0f0415c80431f8a2d445b58b390a4a0f741208ad9009e18341d843c19fba2ca2149c60b05260ad47ee8abd07822c2c1638b2487830ad47ee8fc5159e2bfc5868af70c060f02567c2b51fba0b1c168823b16312af657e82c716390a4e3058fc505262cfc5a38afd0a4a08f456583e1006a088c3958db50aa22a16323823b16590ece772854c8527182c7e283b30c062bc455e8aff1fb63f145a78293150a2b3c2b88fa116252af65788abd161a010c7e98ad704822cdc111864715931cac6da8f92957b2bc43018b35078308f45638abd0a4a084c1ce83c116023e8457a85711faa1c921d9c60b16ba0e747e28ac915fe2d3c10680431696180411187290e621cbc3bc87c910020ecc3108fdf0b1b16343e04ac987ba2b245848b0d163f010c58f4b0987ba14941ce838b071a0e3c59a8b090c022d4c11c84f309ea0acc012826115ca2bd402082110ae237ac1d84b5387ba0e741c5838d071e012400e801f00b20acc56384fb100209843b88af504222d4a59ac04307ba2c7e77e82228c17182c5ae8b351db62c7c5a44b27809e059c03c4b1f856a2c3c0218efd04412b267e28b1d163e2bdc59380431592088276dcfc516a22d247ee8af7164e010c6cf8ac99db608f45644fdd87160e341c782ad055613d400f8238966b3f1414ac295167e0f847f142959f8a0f741f182948c17182c5a38af1961608f456a8fc5169a0f7c02780430476367c59a87310dde01e40b38af09faf025c060460b8c163f747eb8fe3847a2b2a567c23d159d3f866da854e9faf010c7e2823d159a0f747eb4a8580860e747ef82131fc10a4e021839d1fbe084c209856f150a0a4c7f0cfd10e4d3f7e7e2838d071e1484292823900b22b32542c41300863f1411187310ef20ebc1ee8295847a2b32149c38b071a0a541498a849fbb182c11e8ac68c173f143054fdb87c63f660218fd79dfa367a1e0c0370a4a0f84027839f0426104c2b783af0ee21dec3b986db0f821bc41e04fd5806e0f843bc83b09db700dc1f087310ef21fdc20c84131db53f4e01a839f0dca20027e8c7331b3d3b6e29283e1009e1ca4398872b0db61bbc6da87e300f201dc2a781f101c6178476d4fa187160e3c2c380b304c1182e1c5838f16922d445608b0f16da0e7402183e3009e14943058b170c1a1fdc20c841315c62d540548fa08c1b0e343bd87730de21ccc6da8079044215440b182b50646191419c8b388c17149402782130ae2367c39487310e561b6c3e086ef078336d43f183c10c1a182c30380790a9e15442de8f630d821e943e34b538a4a))) (q (q (ReplayFast.packedGroup 6 0x39ce0a48e72a063016c1ea502f8c0640b6090829aa0572cf41d7502982423fe23f9c7f30c91409e057825ca00b00d48024b018a2a2c023a2c3a10e89201628988049697104c5a546198a1a1862181c06106052dc60f88b709d6b07dc75a500f8a5e403a79ac1f91e69409601d8d9e9fdf00fc7f74e91807a3a427fbc50d1fed3bbe0768eee9d8b0634762502383f2393280fc51b203d40260ad9008a04300d45904b3f82a62cfa4e6c04313993dae1b78f6a9d4b07b47524803873a200a400c39d10011fc610887f08fc308343f04d9b8d96366a6dec0f31b79407e02183aea03b14942938cdaa037086410b901987060e240c983649fa714347e950178a363a2280ac52f0a621ad217bc62d05ed404e27b84ef0ad1404603183d2a01f15dc28e8504a01b14dc1ea500b80be0792804c2330621401e0ff80f103c9347e68f900720120f846b65007a00e2ef268fcd1f200e2ee268fd0091abd34761ee8cac9a2f36141ee8d9698e3149c1164c6598ca0b1416d8d1c98cb31bc1638c429883310416382c518c9310662082db1a2d31166388d1f05b63112638c2c7058a31c2804c3e307be3602803cbd307ba2f1a802c7cd00e9214677482b08993132407981e4909f07cc0b644b7909e214428244a38b0e02cc25b84a30819400e2e985049e6b038479a8e74a003038c2de8430891f02c4247840c9d13010c7444fff814e097a76ec1ed1db93ff618d831913593d4e3618f529ff70e7c36d87c107e62b8a7fcc60305313bee36181f51df63d8a7fbc3dd1ce13fd61b381c29fe7048c7ca4b1d807e2c727f8c7a10fe53fbe1678222964f00cc5934fed9f9e088a58fc03f163d393e02083b10ee21d3409082991eb2393a7f5cdb10dd53fa6053825c9fcf1bc43c14f71806a01347b84fe59c760eb2380c1f90e013f3610885091f993f8e176822a9fbf0c7c789c16d1d020e5271dcf131c753f76300861e9fb71dec37d8fd69fab3c4c1d84fd387c61fda7e8c57d04bd3f160fd86cb1f830e646fe8e769e2f3c5c1d747238e46042278ecf1d085d3efe3cb842e9f7b038c7644fb1876a0fb27d0c57d0b591c5e36387169f3739ec2f44f9380a614b41df4dcb8c02372c6ed4f579ca6192a781c14903ea1af47504edb83ea3a860b687130f6e134a74fc04d0db11b863708776950b13a45424e91882a37a2744cde91d962c4a53aca750ef539860598587081d03ae00e80d281cf039c07586d89bc30d241c14dd19ba204d26e9c34907011b9602186e49b9f04ec6e5ce610c412e1e1878311054208d4282426f81da09ba5bdc1ef16e72da426941379c6604da5b6cb6707312dae3638e7516d339ec2f54b679d121da25abc7cd00f92d562bd840696a7016c1e94b518c560524362832507321d9c38987a30fea05bc5a7c44d07c2192a5a6c673033e0d8a5a5c56f1587144c5614b4980ca3a825a3c37b1c892cfe1968310967b3c4c2a74b39839e3a7a59bc05304592cd6143825c96672ccc16382c916f12cce5bd82db170d2cbe19d8ae0965b1be46f04b2b89f6097a594c3491c792c6658c83d4964b1ab42fd4b238afa16ba590c50f1b3d2c7e16a81ad163b374c1114b1b8af6102a58cc42907f9049604c8417018102561d18125012a1b62579c17702e60792574c527009a08b2573c37d05610ff604c856f07f92b8e29283e1009e0efa570c57113392b7e2938f2e8dd31ba43934ac18a4a0f842a846dd8e6e1b721fec41707f929d6387813a94e710641d74a638d521a8c349475f8c823d5a1bbc22306ee1d7c39649cd807600d45b941ab8e6e1caa072cb03013a2ba4571851b00860b9c57080e51652088c398872f0e1a1f2458d8ae703562c8c6ed8601163106ae1c589fc81cb146c021805907160e3c58e8af3167a2b0409082230e621c3409e81a30356069c4e682f306d6298c1ba8adf14ea0394253872114e61efc2674b1d95d6180c28d804300b20e340908b1d04461ca4398872f0e9a1c343e482990276187c17681630c8a0ce45954b1d8242180c28d804304461ca4398872f0e9a1c343e4829b0f622c661b78620962f146c589c04304452b8e581809d15c52bc6569864895c72bac5708b2116c204845714ae195c22b9c16d8b2895d32c0c04e8b1d15d22bc409082c516922b8e3018ae295e32c7402c8ae916260bb459682c51ef62c745748121058a00fc1c687310e5e1c343e4813b02c60b9c5a483390a32180c5784b13807e0b140908b490a32180c11182990e9a1ca2571c03f0a322b8c1114b119d4a1b9c3b14b0b83da3c0a571c38b0e621cbc38687c9027a3ec43104ae1858e0b145794adf8a36010c1ce820f044e3b7a56dc51b0086367a372c6e51bd12b562bd85b295a71db43fd4abf8eda0e62535c375145527361c5838d14d60dac4e64abb8dd21dea04ec09d16051fe62088ddc8bdb36c4116409d813a146c28c8b48813b17b45a087f9157e2b8c5a085ed0ff22afc56d8adf02462aec02182db0c02088c04e87310e5e1c343e48ae0957f2bac5698b6716d60b6c0918abf0086088c04e87310e1a1de409d813d1bba0ec40b18167034610441ed8b0b15a92bde00b802501ad2b4e021824515ee0b6c11187310e1a1de46ee83b108220f6c58881a31bb604fc599816302ce2b4c02280911613007406b4af780862bdc58482230e621c343bc813d1bd2) (ReplayFast.packedGroup 6 0xe643b3876b0f461d4c3dd84d31522266476989a8952342ac7bb8a9093d3129c34889e9062a0ba24f5c36b12e127a685886c512ce0e64145876b0f761d9c3fa86c509a61b1450b8a3521c6295a4b3c1fb03e607b44b346b18d620aca4ecc7850e362a744f489d913ca3b144f54a9d953606ca549cffd1525216684a885893db27b41b6837513b127b64f6836b153944ce20a8d309ca71b0c7298f52a0e3075c0ef80b51b553efe7df876a95a72b4c838513180a608ba534c0e301c229a2897c2d518dd44b62bb85aaa11f0c84847512b8d6200b27abc6c30c563d5a4a0c1bb041124f649e831f0642250249eca0d064a24f2894d05f05a236166b88d8507be2f5a030c15300c1441614e910506c1449e0228090a0ef07b483b47cd8f9a01e283bc37120ed20162b88804a24b0c6c4225095863223aa358c6b30d6204a484a4da78336369a681cc9d1a060b1c6aa51238a6e0f62646cc2d05923232890c0f30871311e1638c46a0ef1b1483b51098c562bc24cdc31b133541e6362907880c301848844f5da0123d720d8c6c70361447e29b83d080cf03c40ad80668bbb13a42ee511d8042007400982331b5a019a6cec1a10991210e6ce8a0d064a210a789c1491e25446e1928321130d2a2e1908a8aa1df147487751198d661aac35886a5202a43bc2eec4eb0bb92a6e0c181811535442635986ab0d621a9488451178afe102a88ac0a501460792889c013002a03fa888c12b06960aaa84fc62b076e427c226510f8b020972886c0af03c9442e73d90a4a21314e411c5107853a2d1c882c1d7061d306e2bf8c1aa207004c00e80da969f0c945a7510182820c4a403c183100d31162c0825a8eab07d486087b70fea1b0c0a38755188a3d4278fc3b709a63c7c75f508f83da0dc41ca4e2b8642423a4fac0e113e932be27a84fb0bb92d3e0a4862b03e61b141ba8e2b195e1d9c3d187f5169d2af60a3862d157943fe18f8a0ca1fb0e943af88a0a1f743ec4da836b13f943ee1b883691371409e1af902706c1420e0cd825c8e3b420c38e50f9a1f20c4a578c3251e8e185c57850f983ae0d9287bc5770b5943d60c98379053a0d82879c21504320c32878c5811fd106c60f484d30f6e1ed43898719036205b278ccf6b06de060478c50ef8a5e15a2876c5770b5d400e2eb9002a1d72e3c0b38c28890b121421750e9938a0dd452f50e7803600a406d50e586322872789c1f31e254376193823121b9438e2a590d4a1c30e94450875f1119437e118832f21153c4e09983711e254376150830ca1b71a9435683350ca9410e18c8a109f570c947d54c45988a410a86cc83f10821412458c8af11621412454c8a51152141286bc1b701b5435618d9042a1a7038c0a650d181fe0792867c3491fcd3ec6055825c8f233b143c88eee8f2703b40a6c14d0f253dfe0348fb09c3338647bf4793876e18bc3c950cd8ebe11fa865cd371a5e0f7469550c9864a0c844b650c782462c72862c3751385416e19a905a957b2af432450c38692096a860c6c309a542fe05d89baa17b009400f80fea0f70a746ef503599f20f8c6784ea182be0c4a645cc41184e0f845994c45a06a3a82620cc451882322c65e4fe798ca32e461482c919113e660278f991fce01da599cb3320f542ee60c8647183942e678f9000a16f2dd460c83e31819322e16482db19151e4e3c98430952f0c9418c8a96a16b347465a50b386ea366a858c32705d13d2e3238f4a99eb33d41ee8cf09a2f345c6b84d1d9a3a3292857c149215142b614e8b46a157051c17b50a9876e18ac22650a783ea1d52852c6c7099931066228c2a984f310461350a38a9640f2850ce5d07d9427e0e584308e2b2e3c65283e3196901d638a8074a13b14947e4509b808637a2844d08917a9426617282a3070d425e316831d0c9540f6363903d09a52d5e01a8b56a12b04ac0f2509181e64242849c31f063227ea848c0a50152132483a8438a11f0dc46cd508d864a25aa845c15f062117b62f687289b0f007c04847618ec21f925edcbdb1aea0f7c6c34faf9f5e1cb2844cd6f07be360a59bc52d166d41ce6958bab07be34ba7ebc12b20e52e9e0f683751c552e0e01d8b2d1fad2cce5998b83058a2e9a843c34905c906c60e381b0a10b0b6c80b50838ea60bda840c349070d369e0cb8da69d871b14657c1f31d85321e1648c20984f32bc61382c9190d06d605281b4a0ff067c1b24e1b9c3601f26e6c62d1b9a2dc283ec52715d21cd639a854ea0f72ccc5ca507983e641de83b8394a0bf2e3c82f8ca4a0ef2b4c3254bdd979a2f741ee8bc4a0eb018c22883d6a0e70d2c1585035806640d2838c6b90c2e1922837c62d028e375a836c6c320d707d426940eb802603aa834c321062e286a0dac1b501a5419e20987f6a0cb196c3e250639b6608b2830c0a5036a036a81bc015206d417e1ef8caca0bb0c9451c496f863625ba82dc6a50d5a157c32a505981ce1fa282bca0f0b22280282ac3b70899414e0e080d8a0a312c4827c4b501b1358e1f083e31ac5366e73b8dfd1b3541363c38076a0973bec5024f579eae134a824c2310621411e1188b3ea08b1be409250438c5a192a820c03700ee40fe70d87f69ca7394c269503d8f721f6c2f24a2b86e60da4515503b814e035a81cca4706da288281bc01d012140d60268ae91fd601da819c04501ad)) (q (ReplayFast.packedGroup 6 0x2b7628c8add2255472e28e85f50b59418e300844689bb025c8e584dd09b6418c12951cb9b3e17b439484e10e7e094a2f6c5ed1b3d37f673a8dfd224947260708f328bb30e3c2ec86b4a38f14cc1e84199833a0664016449583b210d424a51c583fe387a6e6c31d1b9946168c28504a3870f142eb843ca38310dc21c86ad03be115a8dfc66909293af60cf8ebca37b076421c51bb8b9e1cf28dcc0f3087946de29886390a0946d62f886b49557130425e84bf09762ab41e18aaaa3671b442fd51b1815237b28d7c423235b02a406b4e8783823a1a8d5c0a301521cf28d4c6d51b51469e39f809f04aa061436c4f07806201da226c4d11e0e11326f2c5cf1bca3ce28d2c67f0a22164a7f9c0ed1fe51c7608f811d02421c728d1c38d0c6e1ad28cec0652339468631a8654a33f006401380d680bb017411c4c85990a0b6c1638c3ea33b14fc1ea4f2b86a23caa642cc25059232128cdcee905593e3628c8f8ca33319ac1b24e5181da39428cbc76b0f763d928cac51d0ad1464e31986310a0946461cc81cb0ece1c4c796518f8afa3ffa8c6c6d11cbe18c432a518b8b7a17a2749c1f71d2538e60fb80e30d9216f471c51898c56192a198c3311d553a4e7498108a30f0a3407e85db22f210ea796c1f11e593a0674091249bf71a742f54c87864a37ea5f5cbdf05922faa63dcc8718f54616013840c80fb02dc072407b80fa000403d518386f23d0a8c0c3d1223e45fe29d86b4a2fb40542b4517b842a0a0a8bcce3d0505455611d9154a2ef017c1e9517583ee0e5a3a3c5bf04e21d1c54951738b7e17a43a3827095271b04549414d947229440a68a1a9fe7171c7768ff304e145ae2de86c10a9617ac3ef87e50f4645aa8b8ce93020d45be0a9817a98c331846354dd1807e37428b6c247048a05ea79ec21509f213c479e516b8f2e427a8b4c54b0c95459e4ff8373147545962de901e9127224c44a802ca2c713a427985aca2c316f4869515f87a20f5c02f873ca2bb27f41b68a0ea2b7160c20351598af216b28abc6ab0d4217ea5b4c6c116d1455611e817a9f831b140fd8fc09fe71e5c3a44eaf8ab2157406e413f8d923abc1c941398a363fca001c13f000604e25bdc6c716f517961f885bd0d76164432d85e50fca1e143cb848b22a707242174d0f824604846874c6198ae0f74630430382520c0a8a0c51b228143be2f790eea1bb18ec86e50df8c6e437a855c31d21553afe2e38ebea2a300d4110514f8a2a4092845c64121153c762608f1c9ff714947fd514d9a72300420c8d2a9fb73f6c1d74e87808a10847434a218afe101a4deca2113790686057835502560682806c05b2019452e22e8fb6a29301040218c289cd3145c0208e690c4542961038e1e9f371b1c7cd90a48fcf1f9c89251479f8a28d28a2c50f07c2013c6e2501f8fce3a522eec5dd21d936261f183df1b112d460f98b508fcf1f9c5484dcb835a372a6d5cdab1cb13bf658b851b00863bf265ec51719792bee6568afb19693b2e58b8ecb203d450e17482fb05cd4506289850d197544fe28785150a3635d289eccb7082632c289dc6011b6d44e63018620a25718043104e2186d63882891c5d31c06448281acd2b17560f8c69b4ba1a06a2e8288ccbb11aa20f8c6a149978636265a848c04d1b8941760268e1a84ff09fc8874e1b8a2a371601a8dc504451fde3fb80371c353bce10c912a96cf01046db40618962018255ec6010c352aa628a8222953715c404b8ef30181198e027804d19b5018625a828b00c2198c86d85430d4a1aac34983670b6e11b472d89c313b2295a544c6c716e527663648b671d31198e331808b06662a1c142828b1536198c045820308e6440c199817b02aa448c0a98abd016e446468f849d13b12a1e10189dd935205ea4eccedd137607b44ec8a890d922c2c4ee831b150d2a26554831b15113b764dd836b143d2af635590f11c962af254dc66308e62a6a710c18116152a6e0308edd0cc6022c10180f31536388276ec6ab0d4a0dec349496f9f5625bc4be4abd86f60d8a331c28b00c2129c25a86ab0d4a1a4c1b3837b0cc527a618e8abc8cc7127435689e90ed21f6c3b587850e3616dc72d89c314ae2a445208a55144a198c76e84170fd528861b58a209d8b3b144e24ffd8032009c06d4d9d8d561a943494b6989a6152c5b44a938a9617aa4f4c96713d21b141cb49999ffa2a4c19289989537127454d4a99a0ba25ca4ecc3910ed61c6c4ec86c513762c2c76e818315312a6e35985d30bae380c848843901b641d400b8d9c90b32a6c42c51379b621ca411051258d920e627c0c51b1f01265618d832513292a6e1929124950f060c0c08a8693bb2a6c4ee407180e205ba73dd0a51cf6179a89ac2150491018625a80609c8b39144e150e3884a046284ac6a50d5a19527e4c5271f91420e3f38e949da71a441744ec586d6289a722c36b14492e1e19390f3170d2a7672b90831c8901862588060935307440ef811880c30a2c14285770b5e14744d4820301160ccc124806102f526a62bb828b0b5e416c253858b0b6e1ab44b389a9153a27a64b389e9062a3b148838a291d1e3a545594ec59f5625f254ec76b0ed21eec3ed84cf15662a4636485e893d30e643648a5c9353129c4b38285051615dc2d785dd0a3a27a404683ed076a0f0c34886c505ce0ba4858828f062a) (ReplayFast.packedGroup 6 0xe6c0b7869b0a46071c7aa816d006611147b18909123e1224243811f07ea392409e44458066148c0918ddb0e0e1b6c3cd87c1088a17045718f76838f0e6c0e381490286242448f84891d3a11141fa84e682df1af40fa84d30f6e1fd432487b30f461eec25d858d0fda170c0b781490c091fb60fa86bd09a61ecc25d8f030c0b419448f458d9ec6163448f45c380661eec0918ddb0e0e1e6c831858d8cb61f1a22bc1f50d7a132c1d2921d10e605247aa806908fe062626987b70fea3dbc325406d90b207d435e84bb07360e9426987b70f661fd403687a9242205bc43488150282071c0a481430966127c47188df11ca115c32d8e9d091218943e283f50c0a19243258523088a1854273406d83ea1af425d82b507361d4c03686050312051c31690ab212e3d640b68649042604842858527009a00cc6ed87071b621d343e084d318e2203c3d985c31f09062635e806d0c0a1e8c0fa82b5073621a440a84b3093e134c46f88e50f6a1e240c48123006604f4383870b0e1a1e6c3bb87ed088a3ddc7a991890a4a3fdc30a858d1ff6106a302c6050c2619220c4c1f50d7a134c3d987a9074a0e9c0b68f030282071c4718e9d08b6115c1f888dd0d5a2384039843f01e620b2036c7530f4607d415a83a51ec601b40b6814711c6116c62c8c6307be2372036c1f50d7a12ec1cd803309a61ecc3df8d61023e04f4383874d031224e40c6818b101e205447186d908b601b446e480f8c5a42ac14d864883130e6c1d38ebd093e21ac407886903123a7c7ac4d618f5200cc1d3848912723af424f886b243a21a47c2864b215647cc7ac82690a460484025822d027a1c3439d4939874a247c472845b212e23fc1f083e31ac1216e42d893924c307d436184d30f7e1db464350e18c5618b4870521d874a18ac316921ca4bf158c124525d8d961afc4994f1b86ea3c6a79acf351069496e2db8436a4b303cc21f52578d7e3a4a92ac3b71d7d494e36485eaa4a316f42df923f922e476c462503d81c6038491f4f298b7a40f2780c3751e523c047a3524f84ba0d72926c3a5074e10e2925c0990aea09520eec1dd0d69492623688d4a48f18dc186524583260d7276fc20d0076026476f4f61841a14542b78f6104451b9628d86e4a487038c92188cf23b622da921c0e101da20ac920d233119d137601d84dc8faf00d428a87d6a3db0a74186830b0d5247b2833c51320cd48fe45e91db120d40fe81f8078a26314b4898523d8caa1aa4349523783ee48dc08480df210d48ee2138c15113148e601580230052006c44952378ede202c45f523590162472919c3a5074e44828dfc3a7237d48c60fc8106a45f07640e981c2a45b16fc38b522b83f21c5a873d0e7182948a61d283a71af2357c2098d82a44f0e941d38e90a44b02341f65223874a051c0a488e712431d7c4905221905a1d7c41a483b907620c42a588330046006c1d28d811a3e0edc048845f1069487e90f89310d8e24d290fc6c10d8624ba90ec8690ebe21ca8c5c5bd0e2d3636071841508323a8c6c6918a9c0f07e470351db8bb60e941d380fd087d421e1d283a70b9e10fa748c5cf086d370e355843e9ab703f46e14c8f853a476a628c5171d2130be2c887169847421c17442c39a7632e41658d548583314465082db1ab50afe16082d7057d0b061608c2f0586308a160c2c105b2323a90dc68b0d0a1ad290cc53b0c823eda90bd2071829485636686548c6b14ec31a8fb6a403173c8064c85990a4802909c5770af21ad2908c147063a3d52868d11521a13f6628d8fd8a41f104c698513f815602b42c44fe1a27e45046548509194d2cf639584e11fc10eb61d685271679483629d863507b1482e8f58c18a413107c20640c181320302903c0f301de102a69ec5170a1a34f214dc6030535481628685272055069e0d3811f02793ece20f8fb2a40707e486042998c060af414c4e6f9cde000a750c6411d4138ee1f18e3b1fa548066898caaa3ff14fc11d8ddf047147f620c8d0ca17f42fc4a747878f0e15428fdc0b30b0e09728fcc4f509da15a2684c48d22b531263008f8c8b1b1444300858d22550afe15f82c505aa342215fcc53057e3122198c637066145a63159168852b051c14a90aa9d330dac74c4ef786321f9a778c3191ded131e2638ef0a3ef3ba41594fa78c02048c7d349b1952e26c28fac0771fd63cba082c105038a042a6fdc6c10ece1da43fa87db1bf6192a8f9c1470e4147b60eb83609e371afc0c18b0a9d67038c759448b87e2122a3d5c1f701c63c6c800448b89a61eac245510d84b202ac8864b6b8b7e2daa425d1ed183921264258849005947c612189a5847a422a4c4c98921fe26924c4c321064a26228f7c50f043938967128cb0a3db35c420c8d98a3d735b420c8d94a3d315ec20651e78ab6157c28251e589fe13c42d95133980244cc69551e389f213c42b44d13990a344c1628c5c997b143465e4fa3883232da05ec03b04463e8c05e51e19e9e29728efca45064a25d28eec4f309d615a28bdc21722f5476e31b830e853f0a7c18551d99df2070a36ec6dd0459475e01c81ad0185475628a8aff229d41168228730a3a7149c2a751d18226449a49fc1f303ee24fa8cbc6c3232d1e4e2e38792a39f15c42cc42998a4e0bb42a887cb1b621d3411780090531473610880970db13a467488e672255)))) (q (q (ReplayFast.packedGroup 6 0x31840bc90cb2176191c1698d8b1ada31446c8416d912a11cc028413180a211cc2378131120204c4002849d00a211bc493839502c619dc1d283a702da2354030812f0962245c48583b707e235ec6be8c5f1aba110422180410752373a0b6c3210c560e9443b90770a86022c68f413180a20014098818902da06bc25a8866835f1b0c26687bf0eda07ec190839882db1b0c26687bf0eda12740b6908f11a505b636184cd1c5606bc45b91db119e05b41f8858c835f07ec36183a5088a05bc4678dbd16d2235a0c4c473112905b63d9878f0f6e1e8c0d741318d86127425a806103f6133425884730f6e1ecc3d1878f025e05b40c4813110e221b41f881afa1520edc0e5842c831304bc36188ff122a05bc84f88c30b7a0a1c494416d825e1b0c48388f902de427c45e85bd050e2432098c1830d8613343d9878f0f6e1e8c0fd802b004600a400d813109161a6c84f88928263018444e812f874a0e9c92c405180a20c8a038c4b1000901461ca8005093a04c443a81e900a21ecc24e84a72182249a028c005093a0e54098887503d217940a484bf0ea21e8402886e702fa060447990ad168e2394147831d05ed01467bb8f63000a1274098881b072a21d40b6862b097e112433b80df0312249c361847f07b641b43dd8071122a10ac07187c7106e1824192808d0e2204bc0284071a3b648cc03888c2831312741d283a708d623fc8578439122904c609880050a0213bc27e84f7094e22a2098c62b08920e9426586c303ea04c423f808d064a0622098c4cb0bca0e540b68449000a04c41ed847e826307d40a484bf218204c43db87530f66208c0d786e70913038c070887123b621920d7c17d031a21ac5a390ad051e42ac434413183ea43043db87a31ec6110c22086c30292060c40381f521821edc3d18f77096219dc0d7880d064a014602881f502920e6c2448e531eae04c4285860520b218820d7c1f521821edc3d18f7700a21ee40ae86c30cee40f407180bb035e185472986051ead18560b381048c0b142c56587e28bcb05241ca816d000a127443385e511a620ac2e188d50d86490c40345e582da0e54433814903d2170c46a8efb0d86204c0028677073648cc46788430912394c7ab8131025e1274300850b11a6188482c88068b87129c002458d896223321cac4b5000905b60b683238a0213bc27e84f721b105b60a483230c56001436281f31e260e5478883230e261fd40b682d90c910e560f986c506460e543b587bb096a129c73b887689cf024468f448983ea05b438987b72181001600288b4890f308461b82c7187911161d285bf0b8e235c6de88ce8513489c46b4005800a0a2422244578a0213bc27e84f7074a18ac31684b70ebe2112222c6bf0a0213bc27e84f71112210445890e115e10a26002828907eb0dcc44442e384720922144c46f1cb60be2002c00508de001417c8473066622d414491db1cb607ec35e845f0056008c014801b06ce0db444988a1113a224426987b705c61e8c14e8ebb11190a26199847305120a2c35e850109de13f427b88b1104e3d947e087b90f7e0c6c0ae876d111a48dc752815300d2391c431428983f61404015802309de00a427e84f70036224c45888ad110216fc5b4416f8b8e3c7a092c3a5074e39fa002c00505f204941d283a702de0a241fa846b095221ec43688790a96125c252887510de44842f2887087eb11ac09282890046006c1d29013012212a468f886c877712fc25e891e85f7152c6e6428988d6489c1d283a709521294438886d10de125c22c88751cfe21ca0e3c3b7178d05be09284a910f9049600281a3024a24cc252816f1221049600281c705f62154498890b08ae20e409288c52466245c07685c70775049622b88390d7207a4911881d0736476c48b8375064a11143b3876b0eca1c4c38d87850fb2213c0978131051224bc92883bb0392039c37983f513223c9c09281b288af488c1d283b907761a741ba832520f23b0c2a1806900e60fb44804445864a2e9a1ddc3bb07eb126c49343bb8d7207a491183a5097a196c0c181cd20de1f1c473862b12410ee607180e1247d0bee0e3845908d6129401580230052006c487884911f22d3c48442f98a0213bc27e84f71151071e0d1816f882213bc27e83a70b66439a002c85b1d2e0012038c0e1106d01b61d288e10ebe244a007c3a524410016420885b0d7a0e941d381f5000a21ec259849f09a6243c49587b70f66196c38987530f1e003c492875f08b623ac482806d123601c4843843f126a16dc6174071874a1d7c47580f3107a21645b8406d828e207c0fa839b09163bbc1f881c9030e062c216842f07720eec34e831905f201c436e400f83ea1af426987b30f1e196c0a4800f0d3a18bc475806d1236122c1f8915280db07d425d91db2466232441e80e10dce063447b8379053a0c9c171400f8996112423f86bd09a61edc3d1865b0f6612ec1d283a708961104007891b24b61f12007c3db056a0fc41d38d8f18ce2d9c6b34005800a1c4c3db906c800b216c15a83a500da1d7c19284570966127c002862b21f900160fa86bd09a61edc3fa87a3074a1d7c1d3864b02de0014007820f0426206c40c881702923c0c7bb8f55027a1c1c38586db0eee2b8c40083f11a16334c17d8d2882df1af40fa84d30f6e1fd432486150c26192c3d987a90f46) (q (ReplayFast.packedGroup 6 0x9b641681f3000a1b2413688e71eca1ee40ae810908e201c2136c82d000a1184471826d0f560edc23b88dc84db001423b807083070c640b6833b050a22e40c18187851623a20c1d23311c207cc002818308da239a0c1c4d10f66384c3c78e5104de3afc77691311b6602820b6c31f0306061c415923310560a1446783a50ebe234441581f3000a22dc0c588d50d9605bc465856702d9061e0028315025e11b4002829d248e08c464781d70c6e441c1d38ebd030e24b4493826d1d2e21d20c3c0050c6e441c14e92470462323c0eb8141074e3af41d2875f077607cc0c3893304da10ac43b426d805213f42164187800a18dc883925d099a001414e92470462323c0eb87bf0eda00a427e825d06ba0d9c7474183800a04bc18f81f302c60c540c18187083a10a40808005074a1d7c011801b11a20a1c46b83230d9209b43f285eb0a8609fc0348091021211dc0ae88d50f723d9213fc231049109b600287bb0f2e39d474288d508ee232a0c3c183025e0c7c18a8187000a0a7492382250c6e441c0c5925d05f23d943d98e131ca222020c5c46d0009061e00288b7030e1b2c9244187800a0e9c75e83a50ebe0eec468814911a618dc13f818703160a2413787490f7609b2144c33b000a0a243dc826c8513171c409839b02ba1e5414488d51e4202843b7874300d601bc3714289800a1b4c32a84770ac6232c74288d684ff07cc00286e70f6609b67b29248830704bc18f831504da0e9c1d2827f116e233c8de8289074a1d7c4688149074e3af41dd8005249a077c1de822503061d8c709925b04e10a26364828883070e9c75e88d3020207cc0b18005004613bc27e801b22ea0fd43a487bb039a060c433922711ae39d446a84ad08ee12bc46685ab0122232c0398e0a87eb0d9c135824b1c7e0fd446c427f800a00a41d283a7191e0a740eb81df248e110413f843e8883001414e8c8f03ae050431b9107074e3af41d2875f077607cc01484fd122a24742158871085b0de4927442b83062c42136c00523b610aa097c31f06320c54002812f23b609b407188e108571074467426d86320c7c097826d050a20b2136c319063e04bc18a800504da107614e8231248d09b618c831f025e0a14415412f862a0fc409780df000a00a427e83a5074e038407188b7117e323c14e842a825f037c0979087051620a40768832825f0fc406f8315000a00a427e83a5074e04bc20e88291056323c14e826d0857075c21f86ab1d511076002923304da11b4462426d800a03b42368916825f0fc418a80050052107413688d7118e323c14e80ed03ae491c48c812f04ff1aac13f8364883b001431b80df074a0e9c414882b1cb603b41b388331b864412136c3f1062a220407692410b7e0014647829d03ae491c1128e771cb61ecc1b38e1306ba092c13643f1874a0e9c45c80e101da20b489088e0877b18dc18843a9806e40fa1cac3a511e21d7c46d432391ae16f446742fb8d820bea17bc1f3224906263608b0a82db0e9491241318b163b5a028c3bd08863762002c0050a0213bc27e84f711610016002845f00a2228206ac203065a022c8b7407191ba01cc416400581aa116c002813109620e9406a83a723821d7c2e182f9093a05b42a1828b0d86008c00d809103121edc3fa82f700e243544224071874e425c472882d11c2237c039807085ef211c84b88dc82db170c1d280d5074e470400281310962177c3af82f90d861274011801b051602440c48d1f0f6e1ecc42388ff11ba23ec47c87f50f1e0c7431690a7212e3d4477786490a1641f2098c3a501aa1d7c2e182f900a2001424e83a702da404c8e082f702021b0c26686c3097612741d283a70f6e1ecc38983231a3e01a4098885308ae215c426854b0b7a36446c584830f8904c624e83a72422239447488e1026212c446f43238f661e3c3db87f50d86211c46e88fb028e0c7484b8f511db600cc3aa8f991d7d0bde36184bb0046006c1d28091031220ec68f87b303f2211c48188ff11ba23ec3c781470c5a16f407186e7090a1f120c4d06d240620820b6c45b01ab170c17c86c300a2001424e850109de13f427b83a5096e247c0fa80d5124605b423f84b107da24242a1906d0f6a1e2417b89130b7a0fc479081890b163ca20c4c3a7074a0fb42a182f712260fc46b383db182a48a470580b7009e06242c78acc85ef0e941d391db224223045b58834831310741f8891323b648cc79a88c082db01442e180050962242423f83eb00d2014406a89230b860be427e84f709de140425b81f5000a127448f83a5074e41b47a887b902ba04c40369121087239f441a4131a0da1ecc3c783f11d46362c0e58f4b1b1d03562e182f909fa13dc02884ef0a0212dc0fa8005093a247c40c86c307360e941d380d50962489c484891307e2134c25a8d791ace1ecc439847f07d61ea43f58d8b18ce198432f81258a1a3fdc2928dea81ab170c23f83a50aca0fb2038c3f1179d0146002849d074a0e9c028846f00e2249c06a84b1244e242c48b83f11af20edc239890081ab0014028846f00e224bc928921f093a249c31584bf074e11cc48090130a96362c6c884830fb901c6098882702da1b0c098800500a2127433b8029003607e47b287b902ba01c425a80d50312228c44c8863024a02ec44e908701be041a0c4c3db074a0e9c8098d1f1a2e) (ReplayFast.packedGroup 6 0x86410a86cb1d1e1dac3b181cd05e61f120a0c27f04ca099c25d83948033229442f81ef0432085c1058e57111e060419f8019028208546674141820212ec10c82170416395c447827f0a0613c427f84f904ce09940a0888b044e1b2c74782f50ed607340a382ef21b233fc0458245174634142879004828309fc1328219042a3a8444f84bb0a0613c427f84f91d1e1dac0e6814102920c2c19690d88033229442f81ef0432085c1058e57111e060419f827f049a009c00c882501a60d042ef8393052e2fec05d88970b4e4754683429784fe099c41280e109760d0c14b888b072b1b2c17a42978976086410a8ea1113e1b2c747833d0ec60a5c45743938bbe006401380d3104a217c105821517ea02ec44b85a723aa33421a0c27f04c60a3219fc219042e082c72b83a519dd0a460c387668417086445983410726217c105829105be2212148c8b306820e4c42f833f04173a943b287d90ec61d5c3b38503043213c427f84f9042e090c1228291110a082c447835f06ba195c0be8f010d02436423a88b0872722cc1a086bf072a223c1d38315048609141c987670ec61d5c105888505230c9c1998335111620fc0c388ae8417197435f881104320854105888b1d420cf4196889f115e442441f420b84fe08641058215042e0a446738c83198634141a28ba3049a089c8108035234e1ca21d3c3a7067e22121d3c21905bd0e5610c821724890d0610c8217074e0dd41ae819310bd0cfe10c82b6867b086410a832f248d0bce3129100852f18ac3e2427f90fe09fc1428824851316f4915427f852e408c43f828901c609fa144c289113509fe43f8297072a0eec2de83690d9607e425d8219042a085c4088885067a33046748c7f067e0d0417981cd1e66375c78e87e5007614ac3038f6104fd0bce10c821502820bcc445832706150cf61ca836910fe0a5c1dd836d11660a2410c802709fe085419e8cc719120fc43f88d19093a103a1f8c7410e7e1cdc3948b37043a143c70743bb850e22aa1cac29710fe07e47268367072a223a14bc29711490bd61a182f305ea375a1dcd19907010aee6448c93057630a21dbc5bd0fcd0e9e1b6888e874b217c1b5888e873707dc89243978a9637ea14bc4a5052d0e5610c821706ba0d7c0ec86ab22f50a5e43f8897050e0a5a1b0c1df05050c8e0fb9164852f0a14144829685f30db48ba429789fe13c42d7919f004e102c60a428981fa176c8bd427f8b7a2a42136c65d1dad098610c82e480db067c03641c98432085c1bd8e56838f175414141ab876e1e3c3d084310d3a41520c6c2891ecd062e1538364830f1d4c7af90aa830b176c88b41698c060f7c2968517006e0e74026820f057a0bb4898873b0e721cdc3c086ef0ef21d3c3e18f930c1601dc1d78ff9052e17041f980e302d205940c28f1c82df0d841ae85851fd105b68c48ff11eed05ae293850f0aa104de0208137076104be7e28a7a821717d460a407186e6279a036c219042e19cc1b240538d922db2007c00f175a0f846a2400f87be0f745d94005801e001428084ef09fa13dc23688a8805318dc90a40238a2e0ec200dc2431a3d003e7e2800f000a11d4420400f831609fc00d83a5001e347c44a400f801e00a40f985430bbe0a140114029862a0014014863700a600ac4974053805209fc007831503ea001431b802b12060e943af89230d960e9c14288c702de448448c402b8da2158c32a4029801e0c640c340238a0213bc27e84f7115222b444086cb0b7e2dca00dc00f02260a2c27784fd003616bc25885ac80370e9c91d400f84fe04bc18a802906320be40f991db074a006c007802b072a01b43af8022805743f4471401b80a6476c00d882f11de0a1c1db87ab11e9006e02981f323b6006c470882d0047038c0b681088037476c011801b02c602440028501005608c414383bd248e075c0e8828f056201c41d281c7106501c60a484bf03e6476c038878f0f42042c0ae87b90ed23d9c0b586e7031a06ac1cb8e950d2e415448c41ab86da06ac48e8e85126d06ae8df88a282d7001423683b8821701c43ab81f323b6042408580e3123206ac0b587130ece1edc74c8e951ece12241b683b9095e24720d5c0b701c607240f991db035612240d68f6b1bf2247424e89148357070c1b3837f068a197491a407183e6476c37e87630212042c07180b712323a6474a8ff50911014e0f991db074a23b446e883111f61d7c26080e311fa09b40294029825e0e94038875f05f200a44768831117623f413681f101c212fc029c1490e4500a617c83a500e20bac014812f09fa0984011801b02c6024418a800507360e9c191823f248e06ac5cb8bbf17722eec5cf8b8b178a083c029852d045e18042ba85190dd106ae280812f00560ac415a83a507762f345ca8b9d035644c21ddc501025e00ac15882b5000a19141d285170776187c271860117362f245c88053045e06ae0d58b1687771fa43f78db10e662c4c5c2913117190c8e1d280230036058c27342f9a47201cc413426d831a060447f849f10d9060e368828c80e304bc18c88db00e220b445c83f10ede05b60f980050dfa05743dc8f6711ce118447184bf02921b9c0c6818111ca1264434412f863204bc0b68183105a09b445c818b11ce1b2c13f80711eca0a262da876e84ff11c4002426da3b62384136828711d1))) (q (q (ReplayFast.packedGroup 6 0x1112465c4c70c7a1112464cc41190a3f5426d48c79fd601e2462cd990c8e3652461c68f0d6923060df84d789ae082245fc1c11b9118fe2f283d48c7718fc31d8444917b113c72e48bb88b6190a45cc25f09f60aca2c1c5830d6922de6098c0d07ba306245acc8516660f8c62048b3804a0582458c46b0dad22b634883889157114c23f48a98d6a0d943ab8642869f0d3c1c048a3869e02bc7e848a1869e079244fc6870d1a1ad244ec7c30672226e32786530d6911560318454913302ac07f4897a11611fa42ac03d10a922563238d469127350c6a883dd1a91139e00c84e706c5224667a8cf8911f2f6c6b18bc307ba2f2a446c5b30cca1112431c52b0ca9003e00788631a81222685d8c008533191c2858298910b1fac3f185b29103166c60a487f90e61aa490a487d814e05bc12c487b8c6e1952427c84f181121e611280590eae0c143f5844490ef029486b4875844a01640f2845700b921ce366869290e311745a4486f8d521a8432a486d837a06dc0f2486b907a30a2434c2a30059219e1678f9490cb05840f248639a960f8c5d7485b87ea3b9426d482d905a355242ccd4917620f7c6a1485788a20f4a42ac50d2055214e16d8c0a8783013429383c090a305c40ba81e4909f191c60547898f12035a426c58f03c9212608a810d03c9211e83489fb06362832422c94b0636255a421c38921020b92420c12902c120f616782d3197120ee7dc821a90732a5c4cd89b0906f0c6454748358daa11fa419c03b165a030601d80c0906318047c5482f807641148a7482d85b6313a415c757055d20a61b689b885df1804177435b86b6097a413c827059e0ae4621482798960b1468048258336065c016445588aa3c32411c0b10819208628e8fb28917122c08c481f83a63b1a40ec1ff0ea9206e28d909a903303e4141481784e647ea40ac50b1b5d204e08b81e49023145c738480f859240a23d8c7b11c66008a406c0af03c9202651b8a2d0b2228ea403c2db1df9130619384c08c17145410e44c38986182a2f2c4c30bc918be261862e8fdf130c8cd47ed898643423f5c4c324251f8e261921a8f8f130c6e347c389862bca3dec4c322191e8626191f68bb3130c2ec4797898621423cac4c322f91e2626191148f0b130c8c0405d898601723c0c4c323451dde26190068ecb130c80a475f898638d23abc4c31dd11d562618f448ea3130c77540578986015a29cc4c30a71172e26185ca8d6b130c35a41e5898607922bac6cf0ac6485435486330aea1a4a3a2c43b1e1d1316261860b07a9130e5778b5b02462d140208b0716ca1d1456e8677168a146c3a284c3098a3a2458e8411034612e2392c5170e491d3e3008fcc8e8b2bbc5b282db160d1d0e20c8f808e8312cc1c44739856a0e2239bc02504bd1c961648e648e470f8c77e471b844a0922388c51b059e3a22379c50d1fc91bbe0208e6e8c1b143c026860c8dd311cc19c46e78a320b1c89c46dd8a1a01046f4469d9bba010453a45c783f618ac2e34699814e0a1c12c42f38c560bca34bc28b12a11a5623a89e48d0313ec27685ae8cc3004c5844131826217ea32fc6bd1da119761ba836d12c518be2fb91b48c3f323416d8c468a07167c2d28444868b06ec6e4427185660abc16e8b4c83932d340d9d1fb1d79009e013882480db1ca455440278c3e221400c802706fe217c00c8027039207dc13f80e106ce140c27884ff09f2223c0c0806d0e921d743b5917507221a5434c86c5068a09c445882ed067a222a036c1c9111e06040fb87bb0a0613c427f84f900da3d9c454406d80da02ec255889680db1c6c00c83670365009e459862f094a19dc8cf88970c5e479400c802709fe3054206806d09320e1a083c703020d183681080350e521cc43958db10dde36d456f82eb0c19192e36385ea8c93103439e460d8aa2183403c462f914a3b3400c461f84323f9a30ac51d0b59182e031900a8c1307f472581c2827703ec01640018002002409d46078e4a0efa223c123088d181633486928aab07c403985539cf22a4a26dc55509b6154a2f2c53722fd17566df8b368b8f0c845698f86800b00148f345c3800a46122e0c005236d066600281988b6b00148ec4159800a05622c7c0051df116360028eae8aeb00148c6452b800a464a282c0051d8114060028daa89fb001477944f7800a41c2277c005170d139e0028da6899b001488e44c1800a3d7225fc005200512de002900e891700147b64489800a29ba242c0051cbd120e002880881bb001406e4457800a36b2016c0050059111600285048887107c5aa444197d62fca218c219042a0ca472a41dd83b607721a0c1ef068110b60fb839885f31afc17c442b8b7e494a15fc367057d10a603291fe883b1b048b4440f83f637f21fac50f15ad0fce80d80188317065c0c543f18656323a1ddc03b0f790e9e28d8cbc874b143c7f7439583f624fa14fc157053d0e4e21290528687029c79540f9800a098c13f80f886831af470c433fa24646e217ac32120ed0bce35f8af085df08443a24297863a2dc2126c6c521a9089e14588aa841703cc39e4019803212d41054141a0da061c3db40198032129c10540198032086410b820b1cae0e9200cc8a510be07bc10c82170416395c4478181067e006410c82170416395c4478c83068609fc10a8c7504ca099c0a0888b0976) (ReplayFast.packedGroup 6 0x153a57fc51515fe088a5d9c0650a09267e7d78d9e924f2ecc695465d8cba249c1b5899e8b8324041728c23054a17044944d0ba33a342a6b0c129055d357621280d89ab73f646914ceb99d634026a5c57123a9352622289290afd350629988e8973b2e7412d4d298bb6356c07e91789a3303846fa4d158c760c42685d08b07a2404429d83109a0f2c8c87682829a0b176c6824455861a11541854d0581fa0a0a681cee10889188e35a85e50c85187631d830c89bf188c26f861c99ff0b5c6924cf5814e33be13b910e99d734ec1638c9299d316fc5bd4c7b897e082a53fc12b06c529f609482b092bb29f453f8e0712b92ace89283990d8a2aca5afc41916bd121e2438c7b058a0b6c6754ce79a2a34341ee8d1a979713ec5e54cc199820f5a669c2d7225d20b64168c9c99a317ec6d49116998f143c2938fec9503149c115407180e227441ba8a8099870bf41a581e4890704a424142bf857e340a038c37100e1330671885e496972d2c6584401878a10042224bbb83ae2eea65ec1bf03720792647d183056532361c681291e45320e16a8eca974f10447c0412982522e9a5f9c28b17e616c2640c5030b9b17342a046a78d5e1a9c32a4c7b98f6320263ac34b03720e12631c50f1dce367a62fc57f080d26560958129132a0ab2623c57f0819160e6528fa317e115fe2bf8582988735c47c08cb8981735b46058d8a987b2d4c7db85d7041530de1c686370fd5090627482408b37166c8fd48df871a237a617cf3f1101302e20a8c1897d72c5c5f5821a97f733545fb841519b92fce03087e28b373cfc2cd490185d224041724beb807600fc5f24bdb948a25d49308a40979b47ec2134bcb89da16b25e4c4bf08792f1e35486ab0a812eee0e881c28aeb0cd42ba4b8583e62eea2dac0190b6923ce0f088f28f6301043d846118c222e12485c6c112152f0e0ab8eac8a072f0c28143598c220d625e1c28b004d2efe0448083011a009c0164539844a14e21d0c3a11dbd2eee2df8ef6842308448d34bb983e63f7a440c41111012ece9078d38975f21ac7be430f861e43cc22b4a8b99263f646954505a1e614124d0c31f13410c5e18b8a8a93273e3c18b831f13252e9e09581e497471b4432a4b9f8032248e2c68922973b13ec2c289290d692e6e51c832113fd2e5e51c831b142122be41f8325115d2e5686490ff12f92e464bc832514b12e365b28aee924b1b3c1128059042a2492465c8cb0d692c265888b08969f2d3c5074a2b945645721b7cb8d12f10d061b78340971b25fc859895e96132c245044b8b937628ec8598a34970f0b941bd82b2970b0d341564b73816210225b8c0c5019600b25b6c51d0b6523c65048a0d209625b20cac19511e120761c4881d07052d964dd837113fd2d6e4e3837514c129ae1b58a6a969f0dd44da4b479f8a29624b8c97f06da25c25a2d0c514b5294e4e0837514a52cb636286bf14c12c964bf837512bd23c60ed81dd032623c2589ca3b06ea26ea588c37306e227222e0c6a90b812c2e72d8a089613283c85989b487730ee41c4493f8b1e24fa583cfaf04452bce72d8a348a73016429c4af19f8a2822577cd9b14692b4e4e18f1b14a92b2e2798e028f27285c526879314912ad62f288e8954b169447f4a33947626ec78d8a32954713cc1eb4aa1982a28b254fc4f31e1e0f62248ce5b148106761038118832f13d40ce8491005a065c7184a97804a02c44324a91853a05ba547c29d06b92a365a08efd16050d661ac812b0565218e2d1859d0bee17d44314a7586c6065c415835e833b06740cd867486270e3422b802d03ca04ac18946399672384470f863894df0d4c1c381951c5d219602b886486530a7419449e78d8a38824e9cde51e7200741ec494b87120e1c46e894a9363129423f463d8c7a15024cdce2517e126561c581e480eb00d403a49918d4e1acc2fd47358a4e1cd456f49698d462c924b1c3870712252e14e8364927f20941c349399b0635bc1ee8d94926f0e241c382dd0ce524d61688e1a92673f1453e49319cb629ea42bc4c310ae0792497c86f23421e12496c77b076124ae72d8aa0925314c432149278cba25a2492c235123d248e367869292431d5c173491f8b3a168c06e88de923b2c2c4e945c7953e2a9453b8aa30b8e2a8248dc995151921ae435883d907a0b4463749198c763ada48bc33305c924561a482ad09f63ffa489c1d503c205ea47cc38911f20e1a488c0af04bd243e28e88f4921b14742d7490b8d861ae455a4909819a031c2804907984e32141ef8b328f2b14748ca91630d1a1a1c3ca490582ce04e2481c16718d9240614e83868ce319bc338800491ff0e2c35a88cd8b9623322e0c5890b81228645087bc91fb34ac3238d70890b1b3c24286b491f7214481b48f985ba0d9247bcc4b1a6a34ec6958ddd1c6e3f2a47ac7eb0b5914f629e86550c6e08e20acc0c502b123ce094882a8ce719cc83f48f18fd619d2477c4ff09e216b2459c01d116523b6227847e8c73130c1ec44858bca0f5c31c848491d7100c39e48e989860f5a473c6a9069a0c4a472c45b07b11ba623886e891871a2446148e38a1e3742470c59d0d9e168c34388df8c761ad246ec6a9069a0c3a46dc32b0ca9236626183d291af0d246ef48d58c6e0cac90a48d38d9a1e02194c3291d6d23465f88efd1819233e2bc88cd8cde)) (q (ReplayFast.packedGroup 6 0x3626506896d24c228226c3c23121151cde4b68a0b14121cdc5014cff847a08fc85045f997e232cc01e913a859b1a8c2fc42c399fe0b0c16682d1193933fe1618cff1925356e6ad8c90993f191c64f48cf919e0d8a629c2cf05960b4462948fd91fa35b2277c1530c7613ba6bdc23f211525861928960931f0c944c74d6587da3f0c1244d6382520aaa653ce171cba0a0a0f1c1e30d661cf225fc5b7214506461e285d7086d02d60c880b4843b1cf421c85d707ad086e25f873c8073086c01c803f17e1086e614803b17cd04f66b1813d0e161cbc10d8ca70439358e6378c2915ba31a210ecd63043a2fc401c8c289ac7086c64e8bf1185232cc6e58cb89a9337746304cab802e361a416c82d194f0e9c655850b194d340e17f834d0d69339609d843c989b313416d8d4698bb0e2c15548eb805a04ec475460f8a76183a62cccb91fb235c262acfb50439236626488d8987f315c63583e316fd1c3e3878002987312dc46f4be5939e29c254aca951d722aba093cc3f024e31625eec03700822de2538cd9b14f5273e538836b139d2aee55d8ade97b32e3c77e8bbc9573315c7ec8c2885df302c4cd8bfb0a4e3f646b88d6719e20bbc6b5490b92161af43638ab8827703dc09d49d79f12137a221c43308850da61b489d6979f365c6b883e317ad1b9e4e6851904463e24373475f9f8a2a0c3af8a668c7b0f2431e4b9d835a2baa580c2d505ae3172568c5310fc529b662a8be5249630e24cac51912973ed411149299b160f8c5e74923873a0e8c6b545ed8a4e17b2479c2ad057d20b61d385190a1e35da411cc9d1dfa350a406c47708c20f4a3cbc10101791d7e2df87e68e6f07d48c546938cd61fba082c0bb020918961568caf0fdd17e635486ad0d5e232a2f9c57b104517064ca82ae8b1b20b46698cb905b230a21afc29d06521aa41af455d837a06dc3f643af875e16522accbdd1b1235941f08d7686b702bc1ad44f78b0a0d5c39b87a080e3497c03843df95a20f8c5ae4317862e29ea126ce5b04990c5e1908aa685eb01342938d62849b254c05d89c2836706cc25c407180e209220aaca590636285a06ec0dd0d2504de12689b681d718ec755407180e211bc07585650bf217cc03882f50346055409b42f580e2159407585c102ab01c407582f50bf217cc145802702f63704489804702aa15742ac828707be163427b41af862e06ba055c0ab10190f7e6118b9c85eb0bd407585650bf217cc038828b01b2068c312813782c605ec725916f1226055447988471a82312c6958c93175634bc68081210a360f7c09b41af835e2832312c28b05ea03640e082e885eb12cc038856501d60bd42e0c17b1c9645bc4898155108e35046958d2f17560f7c5c642f580e203ac2f985f50bf20a2c01382f5084e15742ac858d82f6370448981551a921d5c48b42f585d210842ac855d0bf217d42f9828b004e12c42e0410b903e0a0a075c58d01d60d9c5d78b0a81d701c40fe828b0be615942fa80270bf2073c2ae855901d6042c2c681d508be248c6e68a2b1736211c42c8e5507ae007c3cb41af863629b2085c7511a0503ae2c682870ab2157403881fd03a615942fc85f50be6150c14580270bbe47ec39e810b01b203ac7ce8fe908220f5447f856b0c4a0bd45d78b00821717d4213810b140229140d78a408b1b15642ae807103fa07540e881cf0bf217cc17483671b9e35ec4a584b10516009c2c6875f0cee2dbc15a85590aba17e42fa85f30bbe117c48b8757088a24a42b582eb0922160c425821b0a322b74394872f0e5a36c43e487d50c42164c2718ce51e5e2f624a5c28b004e252c1c345978b2e37cc3054d7b9b9e0ba42ac855d00e207f40ea81d1039e17e42f9828b01b235ec145802706f6252e47f894b0d52117c4544dcf85d20d9c14385f523f6373c213810b0921373e6118f9c96034224580905e9b9b2c2469248a19f6222820d9c1b30ce5372685f8a2c8faf113c311436186c20ef22b1ca1f06da28ea038c2490bea01c2152c01d01f647a439e40718ac637346e487d709520a945ca914d094e0e240388d24854b17cc2ac855d0fae12a422c86d50516009c25382e905ca24041c382a5125223fa17ac9bb14720bd44ff4dcd894a1f5a6e4c7d7051612a406c465f828e197a3ebc7d70491371e872897e95f3257c18c89b692772be449d4a1392ea0c645094dc39f8a296a6dfcdbf12f127d640589f5021136fe18c8a169b7b410c4b94daba12a46ca6a7cd431a9e104c6a947d78ac61f5a57fc57115fd268688d89a1141917562ea8f929b233f144a94ac38ae22b0a44bc0ad08191f5e6d5889712de1f5a5cfc1c1070d250617489848faf09246d585f50fae453423f844911ed22fe7e28a408faf0a2c5cf87d71157104482947d79b5617cc2fc85f5050e15742ac8b9f0516250445585df19da2eac6498d390ae21f5a455c47f0516009c7d68f9d23f623fc455844f114210dc88988be973f15642ae85f50bf217cc6de8b9f05d234945848d91145536f614385f51b5611fc22491fb124e23da6d9d01719250ebe6f183ae9b5f255c192893a9b4f02b40f249ad9b4e0c7c4d64dad8a8223fa6d5c5650491369e5068325131926b619089ac9b230a2c01388ff0d523d0a6c7cefd1add17061c385c111fd35f66958ecb192535ee2588386970f2e1c1744d639c86) (ReplayFast.packedGroup 6 0x11bc23a91f9033e09148b68e4b103e182448988f9029e0f4c1bc82b3122d0f4e145836723f2358442383d3120e451a264c20313ba05cc23a846f08e6035424f820308be0ccc8e28119111e03bc25984b51a3e10247848c150b8d067e122916e81ab03542648113033d166628885991bc6377242ccb11169d06be5698a5a833f06bc42c819f05d1216619981ae85c709245a48d1e835f132405b80e508ea11bc239845f033e0064101828b126e242440f8e4b220623e4142885905c606bc6b0816f1dba349c5f24859a20602dc072828b050a21641718d6102de43ea49bc19f08de0ee248fc58d13fd0ee618a82198b1a2bc20cfc08b033e247c1dc8e59029e392c264828b043224242d88681170d247e26481130516067c23984751cb20544264891f08de080c4898e4b08be23e414282e31e7a24240a782b506ce2e1c49b88091b1e32da49bc28b2112396c7ad491f8992044c1dcc19f0992080c40f8e591c960544239847507020e2c145828505c635841dc8fe909e6477402e824887a7211c6fc433f806e2bd20cfc4c9021a1324089819f0992029c05280b706660ee404e87c2833f117c1998381071611bc26484730f860e040cf9111062a091449b8013019a0f4c19f821d15960f5a1e9c3d3123d24de1c484b101b5209e6b08caf10550aee41382ba8dcf24041c444c981162a1c04584c8858f0b1c37348d996920a0c682911e8dc3145c370488f9672384446c44c9866613223c9c67f111d1326196817308de11cc22f831504060a1459c8e1109921e4a48fcfe71a3e04ba3c9cb8d1f8a1e4a130c45f16a5086610b8219003209841dc42e389ea13b42b482e291f33504479cb49049121a6287850b0a1232fa411cfe7025d1e4e3c98dea8f1b23e449b915a8f132f5c5c782db16fd1c7651f8a45145a290c8b58a3c8ddf11b425c467d8b7e276232bc7130f463a9c7bf8f76825b077c096813a8bf314ec1ec456583e247221e3cc3508322f82177c0d9037a1e22035c24308e201ac17786911be90bbe03582ef08e60bcc207435999c631dc16d8c3285e71d042d842ef85de0ccc03583350d22103a177c46b00d60cd4199840f00d6458c19a83271796116c32186d70b620ccc2c583150966259c1c3838b11ea14741f683b505dd01ae03585a30b3a15941f685f70be20f6c013847105e61ba41c6863b0fc50bce15a8327151a1a446fe406b88e211ac0354131870623ca035c06b0b4a167c2b283ed076a17dc2f88315004e11cc22d83590dd2237c32b839509663f14584839102621d9c3d182f286b301ac18a858b0aca0fb41da847308b60c9c1ca82ef9f8a126c2598b4507221d9c3d18a951daa2ac44d58f77155901ae238806b08e6116c235831505dd0bce55b8aaf1eee26ba177cfc514b225e45268a5b05e62bc209ecbf1183a0b6c5f340b5980e2fba035c32708d60ccc0359053062a3f141ca813c80d717dc54285fd064e159422d864307b60ad454687eb0b6618bc14383ed13a611ac19985f10476162c18a82ef00d6230448f849f1e9237ea035c3db056a2a34173835907da0f1c416846b056a0f6c0138a6f1bee21a455584b901ee068c0e180b503ce0fbc035413d94b22cb409e406b96de2ae462c8dc311a22f6c41189231bd6364413e8bd90cfa03843c6841b1dfa0ec437785f918fe1dc4035871d239929be4168e2f0f42123408d8ab911a22fec5ed8b1d1c490bbe2fe8a8507b2007400f8b1b14de0b9c159833b05dd04f61cc813d0ecd0bbe41682ef17b529be53788c1098520ae62e882a9bfb24840c24dfb8bee17c43178e2f110937e66cd8a08923f24dc25c41b383660e1a48cc91901d514e629c8238923321e448c490b8a562e8a0cbc4f9032d22a61c6891e906f0c9441b4575803215d231ec5d70c791606265890a850316041404227844e009a028c3a300a1181e1c588a8873f0e7c303492f8d4e24ba0cbc4f3032d247e367891e91b718dc46d4875842a21d243cc21910f104961cf81249beb11cc20745bb8b7216ec3e04dd98586374244accef04e1103e235840e90d30b9c02388688e6f090c44a440f8092109439b8df51bb20c5415a83db17f6103a6fac2e90e6d20ee01d883a9be73f1452b4deb9f8a27da6f4cae9006a44da6ecc4b300912ff64278bfc9ba3350c7658c9c8e6f11ac39b4d45a092077c7a04ca78462206253fc23b1a0a0a32156c2af14fe0ab25ffc57d1cc52fee4688823035a2ae239bc049083e16342c5828d08761cda024c4730091225612283ec8faf10ec146440f9386271420789428d6322546a244838afa2a7476c44439f8a25e213ecfc5142d0126235804884e313dc35a40499ba2090c6e8824500923ea45ff8dd1064e1a042d8828d04ee0fb40c2c68b0d0a1f5c3f1413d92f2061c50b4049905a2ffc1738dd1064e0ad434085b1051a08ec131838f07da329c355827d030a04f406c820916de011c2418bdb0092302c4cd85ed17f504f633b81a31dea1ac415981bd02362dbc09e4185830a110c0128270994f3414567845b194d37461748bfe98a334d469d8d311a5631446004dcf908e34925ffc47317fd373615782ad025638fa38dc0690e35372e1248dc184620a32603cefd180d2ffe235858d1b112fb65ff8efd17d90a061408fb084fb09f41464da78be6369c8f44abf865a45ba3c6cabf0f19))))) (q (q (q (ReplayFast.packedGroup 6 0x52e28481f5097603847208e2d2462042402685270ae200c404b80730aa21f2c6d886d904223cbc0a5872087e726cc2ed89be87b31ab401583b9862a3f121c8d197190d0df6708802e81ab3bf46a3851901a90d6601e8f171dc50d4e841842a8697146462a406d9b6201b2163cf9111e50b0621b843d03be369a155c6b505fe1fba14dc0350f990a5e164902e8393315c8638d6a838b0a5c79290aa836701cc22141b185f628720d7c1c522e5062e5db8d4707c635620bec1fb03e626320b5c54b168d050e33f8adc824f3b14264918b1c89032e5f1885317dd00be122802e818b1b346ce869310e500be0178127062a086425380ca817316fc80f402f805e12c4065402f824e00bc11d80cb094e02e41ed814316de022c08083590f1203c409e804d0a4e3c1c06286f105d61f4419c8645102a05ac65c4143811611c46c440b981961a4405c40f198d6365c16d8cb4817303c4093802f050a032c2538b391352022c14580b9238a1ddc1be868f0d1218fc7f38625065e433205cc36704762dbc18a808b05160d643c4820f009a124422189ab1be604cc5f3876118da30a40d8914f0172050c4538fc681e3049c06584a7027d032e0178127019603c41dc413f862a2bc2078c58d035e216488c846b13fd032e01782850476049c1c484b3019626a440e8315051616c449b80f301e21b4c23b864f101a244c68f8aa081970e2425983831352022c19c88e707e6207407980f103a60a2c2d8804709160a9c0c583d911020fb468f8fe714ed03161ac8789009a47d2017c02f096a00bc0ff8127050a043409f80c5065e032c15f817d0326050423889fe82fb07fc08680cb057e05bc0a086e913fd050651591188197358c2e081930cde21f41b140c58032043406280cb01160ce422b886c827f0704017c02f027e049c25383b881b7313464d40d58536326a017c13f024e0c54145836702820cbc3668381050a043408a802f069604a406a88491056036c06380cd09fa130c210912081b7022c881884108c211942288d1f15dd00be25883810cd6226c8789199014a19cc32786cd06ce0a2c88180db188e00bc0be81b30bba4484374910308ba17920d9c6cd0c8a0404238845d0bca1e1c68f893082fb0e0433586cd0c8a040422e8477115a17943c38d1f13fd050609f8127011608ec142810d022a0e0419c8cc301160ce47508315094e11fc2588ea107020d9c05b910301b600541f68353233205f47f38a0d0d8a366c48e40dba0c2036c0539198827f04fc09381410b1a06ca09fc12702820b1c586813f065e0aac14281c90ddd04fe0938141058e022c6d2813f0b1a080a09fc85922320a2c2d8813f058211ac404413f90b20a2c2d8813e858f0a2c163837b884a16c21a9ca9f1fd10b1e0a082bf024e0b1a0d9c41110b206ca163c23b10b204fa0a0c389024f049c253814082db458c7d08500828305b4093c141024d0a6e6669091175906ce88c8dd082db12940b641af83fe06ba0b6c127066a08ec0b6814185ba0cd40a041af9672070a0b6c4a9035e11ac15a82dd03660ed418a808b05162c4c59290e916b61b042a5816d08b2294a0d9c3ed051616c468f88b8835f0a2c2d882dd056a04fe0808c9d199e2ec46a9911920b9049e09384b1027d049e09f84b3064e0cd4173813f035e12941b383150116259c093873708b60ed413e81b31d721e9c3b683908367366c526412785ce0e1c19d808b16de10441b382b5062a26c42248aef105a2f3c38a901704461ca43a6879b024e343c14d8d0c835f04fc17380cf016e0d9c24d84a51cb606ba09fc28505ce0d9c15a8315011604fc33b869106fe0dec03088c30d12147c0d98b6f094e12741a991b911da0f6c467858310963bf41638add1ae647f46074353866a1e420d9c68900c2230c1bd837f0d1e1a4419a832701163ff48818f9d094e12740d991b906a6082a0d9c3351c2a162446581b308fd0d4e227862309f6380a0d9c5f90e6d04fe14282e706ce0cd419382b5062a0a2c0d9813f0952429459c828b0b620d4c22c846b0e390d4e60a88810f1906ce14585b1011604040e09103161a0e1c0d984d508b211ac0b0884906a6179468f88090b8d273e01282a31fa11e46045879117b5050618a8327028126ae72d89c2926f0d9c145813f9bd612446f985bf1b86164409f47618d922ee21f2c54b15261d841f2418785fa05cc0f2414181160a2c13e844303e62d1c0a081870ece2aca3c3cc27166631046458525009e01dc43487868f23396c4fb8a4914aa1e44512491793f2291452e89c723c23ac2476c89b11d908be293822e922715fc9034909a09a1542483c84715e122e6145810110122c4c45c8ca08bcb17941eb43d99d423da41ec4369939e0dc41b448f9a27a3292249c04d17510776058849303b9233e52089bd1b3522e65da8d57228a3532447c3e7049121f67f4887d09f6170230fc61f1a4232fc1628c72903f207c42c4827842a0194016481f9cae43ea2e3cd8317aa32dc8a28d948a030064467405d844a01648b78e4b00b9124e249840c899326fc1b58a2287a72e5c8a3420390b22c2a0cfc0af02520d5445c4173815e0d545958a7c829f396c54140d58252209a045c08b08ea11cc06a814f018a032c14581731e7a14020b9c0d5029e02dc072810d02e621b20a7c4c901aa080c22f828b08e6) (q (ReplayFast.packedGroup 6 0x19342d1859d0d9e169c2fa828b004e0a1c2f8824311be20b41aa8ed9016a0aac415809d0236372438a9119163e2baa05ac0b5103e446205acdc91dba368c05a435587162a7479b8a7506aa2272324cdc911a114ae2d1828b004e167431d838d0b4e17d42f8862f11522494334854100e2345459f8d0b206e077c324402b8516009c295802a893b1b94695440d8c9a0a2c03582870be21944038865f011e1a44145806b08e2168c2ce86cf0b4e19dc14580270d0a12d424e88df130a3494332882b004a0b0c2068c508ccb2a7487d465f851601ac76946518be20a1c145806b0bea08f44928d648c9b169c145904e8c7f125c23f462b9bbe21e48454625969234148bb88d88bf30f8c5e8415b82b60c2a2f5c6d10a791776123826b159117464c88ac881d708d407545c78a3a458c2c485688b831acc35286ad0bde243a21cc9ff140625244fd8a0b22c22812140c437050210e22ddc27304911626328864d121d124e2498cc88abf1ac469144c99a4a35443238d5482d331dc6448cad171e05a465c40d5894e022c34880d508e2116c76982c30021035606a822500b2023401740d589620234145855f01aa15f448683ec81ab157c04683ed0d22035471f84b103b20a2c2c585430a3a341c2b3824505d212d4253808b12ce0a2c1618a0d14121d7c73d898e81ab16242af828b0aaa1a4400c84b7096237fc92c8543096a129c2c5808b048a259c264808d02020f6c16180d5193916262af9224899339147628f290991157e2ae808d111d1576046855b805e01f47084555979612c43404551803220943a84011941a28240088a048a8b118412b829d0d5a1aac87c44fd916602aa265c6a305fe20aa25dc6610aba0362232c57911191186012801504ae2062214c42916911136167890488970b4c34e444780760b4402784e51d0510be28c803515ad10ae90c830c812b1e940e68095089510861c984250d223c221fdc10f10250fe6284854f1d9e379a1fbc0b111f50f864fd89ff141e28244a4865f12d90e7e36785fa81bb0064366855b0abe037206dcb0101b50a6e026829a872314544cf4323889e2ad213cc28d04f209220bfc03b1f764092028ca2f129e0c8c51b404f8a320b444a5401192da07d436184cb0c8a221c44184490c5605241c88a0b219241b4478844d1ca639cc7ab8edb0f661494285860107c2013c01981230f1e1ea421086eb0e0e1fa403b8ddb22560144571839f0f061dfc008879d02fe111c1fd8e9c80a312ec44185bd1e423e141f789fd1d7a281c1fc83f700a1108609180330a4a1b6c3cd85bb0f822b8c22383f701ce10ba1c8c28b12920e444b6437186e2014a1eccd29051909ae122826a87470e8c3a741378da222142fd405380a6257c237813713850be61cb839a84d708fc038421186be47b4125822504d503e604380f8826f084409b89c684233f1418a84cb13560d9c19082e9136904de108805380a60be44da4053826e270c02989c90d7a41ac3df876d1e8d0be609b89c300a6272435e82f9138a41ac3df876d05ee0c5409b89c300a6272435e906b0f7e1db40b1885f13560f6457c836706da271c31b89b9083b441435083be85f304dc4e18fc505f20c7c4da42f9826e270c02989c90d7a07d426987bf0eda0fcc4e386d10516250c02989c902c60be457c43f3864a04dc7e289c280a704dc4e18fc502c6014c42f832515f20c7c4e388d3136a1994333800511a90f6609b8c8713850be6029878110be0be44dc83bf8ce2236a0a5c6550bf618c43198502826f11ac4dd813708da271a09bc45916a2270203cc0e10b7e1552037c1f100e61b1419291911d25014e0a589bb077e271c02989c50516173c4a189bf00f2257c037807303e2202c37f87a3215e11644e0407980a627142e889b30b9e26fc1458943029626ec2db86ad00f2270c23189c124aa434c3cc89b70e9639041128b3e80f3014c4e285d11366173c4df828b12860efc4e3814b137616dc35686c31eca3ef43db87b30fea384c3c78e411d7e08941f08b3f026d014e1df89c7029626ec2db8a930fca1eec029894307b2257c03c916b1382118c73a89c287b3014c4a183bf138e16dc0a589bb15261f94381807303e2155440580e107e5014e1df89c7029626ec2a585b70116257c0f9832500a50efe1df846d138506ae071880b03561bf21dfc4cb00de084623a895e829708440a584791385052e210814a8423257c235806e8297271c23e89c712be11dc037c9c3077e08444e2814b00de250a108c9c3077e271c14585cf08e208421dfd261138501e64df85db136603844af83bf138601e41ec9230877f176c4d985cf138a16dc356847908c626ec4e08a930a961d1c3ef82250fea107418a8eab026d01e64af89bf0bb626cc07085cf138a16dc35681f916d226ec23389c124062dac3db87b30f7215143d18e1302ba39040848225009a00c403c8b3f0dd626dc36d83bf1d711086239926112bd0f660ae87b9240508464a189bf137601cc7de86c70d8627141ec89c682970a2c4e281f502c61b1c26586ab0b6e1ab426887170f72162c3ed85eb0a8649844e389ab1f8a0d9c18a831f15f226d443f910510522722037c1f50d8e16dc430885d1cea1c5c3d987b90f7e384c3c7815d0fb617ac284814b1366176c4df8fbd1e42400477f806f082e026456086f50185) (ReplayFast.packedGroup 6 0x2092072c191228d01f641b8997134d01de0408087005901660e68059048601dc03e8b41158e2b1456c83df100d016659880590a4e2d0428681db03c207541c781e90116039414981e31592177c5818b15043e1cac6da854d0c8e2d82149c07d03d2022c2e841e980fa076c5a081e103aa0e3c0f480e50526078c581803d056a0164293850d07160e3435782210e5636d458a809712de191490a854d070e177c0d1879715910a4e5818b4103d20ad40728b5f202d09a62868f1483d301f41c686a7130901de03e829300b201345a0803700d208941c68b5d07c609a4080808b03d201dc32286f10ef6092419c82b51b8a2b944088b0e84d32d0403e829316ba2b2402c83e30a4e177c2a787d10e66408458141db81ca07540ed80b703862cec5ce8052817307cc05c41e9809a00dc286852707c624220e6c07d16b9060628d80431b3e1cc43bc880280fb091c03e8e110bb9039e122824322320c542538aee809714443018033081620445b3867b0cf21dc402587728137346c1f18ba480971ec439281e90e9a0a5c0c0880f0c0604841098041073a039c1a385710f82012c209852320dd012e025809b0db1039e31681470242084c020839d0eb61d743ac87530fea073434f8e4f212e039c29185e10ada09a42e4443187c64812209d1f30ff6425a206cc0d035a350a1e8c3d109ca1662205c6e100450fee43b884905dd0fce30183cf8a1a0f3a1e8c5110c42399c40143cf8c42399c40041b3836630a40198b8e86570cac1de43c9865e184444d43af8c8a137a1d6c0ad0276102a1d3cf95001201d21c9cd8b082635b21becdd50f3e1ccc3f0436f81160a2c7a64307886213ba0afc6a102bd0a960468c3c84fb1ab4265426b848e09aa057c28b015d082e28983ae83cf0e2c53a415983fe05620afc6ab09ed053e6e18617168d02be142857d02be3ec476c91630b62185479d820b049602bc0ce827d03ce0df41248c231086089442c82c3029e396c74a8a670ec616fc78540af8afa097405784111db23ea404683fb048641d461188ad10b20b0c4498dd0805f00bc124415f8afa085c34886850d160a941c6825d1db2120c05782a902be00bc183851d18710c1e06a820b01161a4479d857d1f620a9412e8483015e057c0ce89671db242b400e838d0d16162c161824914120c1429e8fc50fc628344d084bf131d057e1c6808b048e02341fd824302be0c1c90a84a708fd0a96348808b0afa3ea412e8483004a0a9427e82071f521a4404584b101aa155423f82af17e6193c17442a59f5215f412e80af004a1a4424184b10aaa0abc5f982e908a60fec017420b896a082a13ec57d1cc6438a105c4b30b61078e2be8fa9114105061c18140836700d401f8b7e832306cc6c841378d8a1b2c553412d826e175c21b853b03c613cc274812d0fc616b2096c12d0bae10dc29984f909e613a4121890a826f04b42eb8437079a082c0c8813708ea449a09bc12d08ea064427485d7041610dc39e81d30486109c60a853f0a6613cc0ef84f91a2a04b403480df0a76078c27a8cab08da485409b827d10de125425c427d84fa3d248c3427d855e0aec4ae412d848610ec15285d70e7a03dc10584f309d20dbc096842709663cc2096c5d70876082c14684e909e6175c21d820b0e7a03dc152836f0b4e17dc27484f309f2175c21d843703c6064410583cd07921cf407b82a50a7e077c68a81d906de11fc04384b3093600b40968cc1054609f21b7c0691bda0dbc2d7802b0b650dbe60a8951031b27cc0c68a4086ab127464942ab85b635da152c5d7086e14ec29981e309d20a9436a85fb094a2212152c5d704161f5a14ac46f224d09f642c83891b9d086602680370a263f4c1f185270ee2481482083a91c7636c42f181f113d22b7a0e4c5b10d022bdc57380d8838b01148d641b98a3a43bc2b48ad10481069e04e8315005617d414580270486071454281a70952347c83a81c9223210840df81b91f3e0e0c65e804711d2131409d845d08be04b4153833883930d9c10c41a7805617d40d341c58966069e45680b590b2446204ec02b0bea02742088425096608ec12180b5056a177c58981a71dfa31dc1d383ad1969069e15a8dd1070e0b7419d882d16de069c1118ca4834f1ca4395874d1b6a065c2a791d309c633148168c30832f34446bb829718b502d604e84a506660a2c259820912ce126c2cf841f084a104419a83270bea0ad418a802b0be217dc1218d1f0e2a11fc228844f139a405c023882d179e2d045a182230c5e1ca4398873f0e9a1c3405a83cf1c62065c19d81e501be398c53682971a1a0b7488c827d16b60dbc0d38294816b169414580270a0623fc1c38920813b0cd419385f5066600ac2f88243150a027424b84a9016a347c22c83d7054a0f4205ac28b1b9228ca04ec28b062a07142fb85f1056a02d424f828b0c920a2c68f90b708fe113c45f824d1bee1974514809d07e502d614585f70be20ad425c81a3228e1c5468f847f089e20b40e483df0c5e22147178379016907161c980d9095202d68a38d91168e110c13e82e7051e071204ec0bb06d62532015c69100560ba42f88691005615d425a84a70d0a10342d1859d0d9e169c2fa828b004e0ccc121847f11962d0407283df1b9100ae2538691081a168c2ce809d005614ac1618906813b12d43428691081a))) (q (q (ReplayFast.packedGroup 6 0x3ffc053891509f612241588fd70c2e005c0ab8523068908d6525832512ed08ce84582350c55056e119815a8357090c2ad4149829207c403981aa86533d241bc8a90849709ac015839e842308441258fc513c1092e125846f12c9092e234832913be2d4423589da84230c54234831b064a0c844ea896513a2084423789e08423022c4a2821113c6396c73a8367137a1ecc8f6835f1c2608c41258e2d13950846234808b128a1b1414389cb01c23d9472d87b306ce26f47098210865311a41cc8325065225921ccc46907323f044f0439987320a2c4a2846713b611a4231806f12c90e66234846312ca0c9436281f30732119c4ed839713c5119e234846b13c2119c930896488d3184418a8fc508d1184634a896508d218444ea83191f8918464f2869512ca11a47e28e5b063e0d9c4de81e313a111a64f0846d13c90ca623489e508c60c6c19089e113aa27443208329137a396a002c6b100091556885864a8a731a9435684f712190c3e72d8a5681a300745d940c981a20324187443f8f02155429c8248861f0c3c016405580aa10fa2f5c51900e917261728379097d166e145802707060e2c80c456590b23d0c5154111a06e011489381b50222015a27cc58f09f1035e02280d68a7b252450489ef03f23464901452b814e3cc2281c28d1032021c12444bb9b2632dc69c8c6d1ade11345ea448984ea09621d6c3471c8d0df661f871505aa4462184d1b90d1d0bbe131827f09110a8e13b8c4480970df4025409586fa02520dfc37d0ac906ee1be8dd6832b0df43ee416f86fa1c7a0b0c37d0f89052e8b78153008a0bba0a0cfc5114904c6567851d232a1194265412fa1320e2207fc12f0af60a2c013848f02620fa42cd80ff011e02241c4838712c623041b282a3177e0eb422d865081ff17c409783e9037e127c07f4131825e15ec2f8848d1a12225c1f4843c825f0a2c035857b0b662db454285fd07da01c4032812f026214342468e2f069a11ac1b384b908e60de40a08ceb15e1050672d89ac826301c422788bd0c8610d418486110dcd04be14385ea81ff0b045aa40b5977e3eda02fc5f10bea1b4414582871e7602d402f8425086e036457b80ff066a0cbc41540ff8caa21bc31b8c8f055d02d614386d1051608ec29e814b0cc1017e1438f3b0bea17c4368828b0a061aa4437831500d6090c19a8131016a03fc33085a70b4a12b402f812f057e004c1458027070606d40dd84c31b59017e68f814100be49140c9816e81ff02d409885f50a0621bc1978337066a090c145806b062a1aa414380ff1a3e203445a8af081ff17d4368828b01fe2bdc22e8161097503fe2f8828b004e169c2d280d1095a03242c780ff025e0afc0b7c28b004e0e0c0dd85c91b5902d62fa850310de0cd4121828b01b210442d3838910b202d415f8dd082630a2c2f8816f026235720b7c01301f646bc39e41318bea140c437833504860a2c03583150be2009c09884ad01a223ac08d81a3104620b438a8c3f116a2c72098c5030d5217c4368813109d214aa098c28b0be217d4437832f066a090c03586a9050e1b44013846509da168c0ca8131084205ba098c131028227fa281c5f50516143431886330a06193c1248ded08e20292359ca3b12b201cc4bf40d781ae029605180a50cb912f61658b1686fb2d8c5828b59097a0df457644478c8e111a011c51700461b7c6db4513807a144c53943f7815a0fda05ac38901690566079815923890c26184830100e10f261e48cd48d63161426546afa42a16c2353c097013233da34fd05714151a763aa86168d2718ec286439387263652347cf3f05190ece32383b307e91a262fa81b88ce707dc8b843478116009c0438081068d19c628a87af1b3d19be13d828c8cd317d4236856c8ccb07b4029465f825a3edc74843c997ee1064670405980b20f221fdc05907f500be02c802e8b1301642c4465d80b223ea328c059152d171e02c85c6837301640dc43f780b20fda25dc059097502ae02c80aa8647016419142c180b20b02062c0590189179602c85e4830f01640c3419f80b2067a0b9c05902e5193602c88ec8c9301646b1462f80b2340a177c05905dd18b602c88e08c47016444a418580b20612138c05904e1057e02c815e8c430164311461780b229f230ac059188d04a602c81288c23016465e45ed80b223d20acc05902b115fe02c857e8bc7016462f45e180b2227a2eec0591195174602c88648b93016442b459980b223a22bac05910a115b602c87948ab3016444e448580b212122aac059113514ae02c88848a47016442444c380b2130a286c0590c5d13f602c87ee89f301643f644f780b21faa277c0590fc5132e02c87c6898f01643e144c580b21ef225fc0590f41127602c84c6892b01643c2448380b236e2229c0590ec910de02c875680af016402b441d80b21ad20f2c05903c9104e4be854b12f5102e50689ff1416280c8b58a048803373472b43df81160a32198c23f06610f460e99154871f07cc778438d94d6014a007c5590f26003a1c5c6a911990dde28785ec868f01640fe884c81f30a7c07c430f802e0a9c187421b8802086a16cc1fd0b690a4e16c84190cfe0f42140c2d5007e0dda10fcf3f23f60a020f4c62b1f85078e00c863708390786040817a83b702344d441d583e23a0479641cd896e42520c8c081010e) (ReplayFast.packedGroup 6 0x35404681cf07da116c31c81ff167211c4235855d015e0c3c1a6838705161b5c4b18607049209ec7e1430f839e02341f6845b0c72023414281ff1672073c2ae83db015e35941798d5b08e2157404582e917290bce1c68a8f10b101f6045828b00fa26648c58838844f0a2c06a85b083f30d8c5e38500839f091406a81cf051607e417941cf8516023428e85b1044e05b40e781d921c5089e0fc828b145616c420883db1bb107e606a85c10516458c046851d0ace16c411380cd05d22f2c47783e7061e07e422d81d9127e1334321430f851614742b388b10bd9089e145858905d2023459c85c10a3a07e6145915922c616c405784b308d60e1c4b186d708b6181a0fac5310909078e1bc829d21ea36841df4109844e295c08486c302f625ec0fa81f9149e2d441928c87146e1d9c3fa86570a864622084ca5d0212089c52b817b12f60c3c1b38fc5062a12d418f831914be282c50c836d03c6289a187c227061d04261138a5703f2293c72d81091f89089e113846b146d089e0bd897b03f2293c5a8846d14b905ee237817a8437086c5e4417b94ae089c747876b0f76022c4aa920302f5089e52b837114160ee4113437186e20dcc25a8a5e844f0d9c52b808b03f2293c23a8a5d1f8a042418d81fd143212cc0a9814b245e0eb20fcc1f908be25ea0fcc45914ae11749308a5c832309146bd410986e2282c76290e9021206448568a1906320c6c4bd847d14b906460eb819108e625ea0c8c32503f104260298a370322073c0eb810912f62d440fcc31914ba0fc450c4191a15a286418c831b12f605ee23a8a5c82131b2c045895503f2089c0eb8e9b1f8a1ee418a815d02f601a40c8810901be07920eac1d5140115fe8f08a448aef12dc26544f9804e13e22b4c30d054232022abc5270c1914f63aa86488433106410c4539823632ac0b18f948a470c444b744ff9486254451689f300f2291214ccc77196a322414c8cb8882f191c65c42bd87b618aa117c2bd045d0d1620b8344875b0ccc1d643d18a2a379a1c5c6a1071507860ef83d082a305440f04431806e10c2191c6a9064507762bf81dc81a3004c06844f18bde14e20cfc1d9033d05ce0ec817289df2d6c48b426187d20982264c6ad0c9902b6056865086471a8c191419f839e067a0b9c1cf02e50c2e14e830a869b0e241c3834d05c90e967e783a4892b3edc5a4807087f701844ab41d580c225220e5c07324ae072c0ea418d831a0fea247ccc717e9114e28c85151b3110e616982d11859096e2be902704b5103e66a91311abd1006369887a836325644bf8a3b14be06c4530412d8c66155c2e640fb81f610d409683d681633dd405881e48593123c30a88971166079205fc1010d4e02fa025c2c9009508760799009010a08f48f88505080608721fdc69714850526528897d12ae28e40a48a4a879b132450643318a4a318a184c8310fc108be3a68db105da3fe4004822e80ab016c02a43078a7a283216cc9d70c150ac61688647213908ce299864a820b2aec40040f989fe13c42d740218026008400f9103091503ae0218c4880c302ec029404f80560f340e680290d221a2c02791a11281013e017828d079a073425a8d5d00521a44345867700c2191484a92151da60b0c4c9803901d616ec65586351056345c85a8ce70c06013a075c28d0c4a0c2421c4061839a1a444a040298d22006434280290b46167434940299da6018401786910052103c0e684b50962162c4c489a1127a03ac03482c3141a263c4b0854b0bce1c1408240eb80c200bc3488029081e12c40dc8dca805312c43458685005214e43c040618d220064075840100c20cc40144061856212c40178b2300c20c1c2bb828d1b820a0c07c810a80c312c415880610d2200bc3458b2321da0a346e082331a0a0b0c20542b180c212c434481530d2200bc0e6801909da168c6e0828d1d56395412486ad2432021c04083fb05d20b0c16c8a0d056200b415390fb109e224c22942b1804a118415844858a3a0e7a030c0eb096200bc348801900c20124200c5f1115101862b38028805f12c434884a705d20b0c5048e5b0d220ba403084ef05161a04342868b01aa121425a80af21f6207c20084e7060a00ba030c6850d160354242808b05160734348858b0b6e425403082c3141a263c7cd84a713591216145851d21da15a20e6c4b1096a00ac34881cd08e2035402441cd839a1a4425382e905862d945384453809237221e6c4b10d161a14229851d073e132c2f790ec839b1a2c34283db039a0f3428e8522879b12c41e6444987b6432c8189034879b0f3456783db0d2219dc86590351f6e11241618d3b1a5634d464988f707562b721e6c3db0d22006434586850b46167424a85cf0bba432c81a8485079a3eda24ac3db0a1a0b3424a90ca839b0f6c31384b10d0a1a4400c84cb039a17bc3404627a42a40d431a90ca8c2700a42d841618c4e196430986b902c21fca329c4e51329193e8398d7c8c970f9c83a463180862f72315c2b51af9185e3368b730812288489f81e48c2313cc275839e8ad3132c291c453073d122684689f888d3194c36b414398da16346378c29189e050c63444678b621a44024439f84d615a21ccc26b0519038607081091cd63bb21afcbe718ae106463643458a2a05fa0abc11301ad03ae045802709d213cc07540178692)) (q (ReplayFast.packedGroup 6 0x43ec335885882a307f40a88609010e16d20e9c6cd01ba48f20dcc46f097106b60dc81ad03fa17c40eb81d3093e0b020e9c1ad0372074c2f881fd08be16641258a8483af11bc2f885f7050e074c199832d062a022c26390bd1056069c41141d3835a11bc0fe833706660cb418a81d703b214f47f3827a837312cc0d6c02b04d60ccc2ef816304760e2442c81ad036635446aa8bb1199e142c17a41ad866621641c4826b22310636316838882ff12c40b7417b8cc20a52098c51d21da04c20b7c4670371053616a8d24823b004c00e82370a0902f60308f3f02f605bc0bf814d015a347c0308f3f02f6173c21e8c61023a090c86580bd216a0dc411e8e9102de05fc2bd81df01be01a412585b30a0e3fbc68b872f0f92063432283bd09be24ec6df86bd1d9106361ed90cd1f5505fe0308f3f02f6107c748411d80c23cfc0bd8e9102de107c08e416f9a3e090c865823d00c23cfc0bd85cf087a02f40ef89692366148a08ec0bd015a018479f817b029a0e544ba85cf0496347c21e90b50486432c1b88c6103a6076406f8e91043e0b0456a8507091a3fbc7ca8731023a047c3868003034605bc59287191126258c7bc893a829b173c21e81d32352125c16040bd9a3e05e486590b506e2018479f817b0b9e02b4013808719ca0f6c630882d0a71018600d828700360c3c0568d1f07b6090c865806123f602f481b8f3919de220421391b30bf60c0441a40bd804e05c40ba80870102131441288990ae9018605e80ad01c6014c030814d049a06b4630414d80c2006c05e8d1f0cca014c18780391122090c86590b506e2177c034818d06b62bfc4fa893902ba169c3dc87691ece3a9452d4061803602f40568d1f0cca014c18780391122090c86590b506e208f42ef802700d201841ad8aff13ea24e437e815d0f1e1da40a6846d08de16942cf8027172a25bc31d8568829b28f44f98ea524aa291c51f886308c60c02030cd1f015a090c86580e300c205341fd847b174618dc49d414d80c219142378dae817b347c85a83db015a090c865801b047a177c18781a3017a12b424c846f206e1024071882d007205340bf8c0b0632345a05ec1a31a3e02b412190cb216a0dc411e830f00d2038c448882d012e02f441d822b00d248bc5dd8347072a27d40ae87b9099e28245c8832b1b7d08ae1b38ecd141229244fb81f706f20dfc0708a2514b63814136401b803605ee056828c829b362c6bc83dd1acd006e68f823d216a006c131830f015a347c1ed824304ea432c1b8817b105a00e411187290e6236c43bc814d1b02357c66d901d04560bac1768ce7033e19741278c2f1a92345a127cc231fa105ee68f8243219642d4131882d02f619146308fef059e1ca41d68db1166e35fc1848d1682f731847f782cf0e5228346d8814d1b02336c2a3831b0455053659b8cdf07ba3352071c30f116d006e68f801b18c205e486590b5059e0c3c13180ad00d22fac44887290e7e1fc423a817b07b6093c42282531d161e3c3d98e7502aa118c07185bd07b605340fb855284a7285418d8a4a849f411c1188d870d5a102c14f8502803702b468f806907b6006c865824f04a6361c0a481091b5e152c0378e3912ed094e00d8310849f0c54630824f0c6e42546a2424fa16a0dc432283db015a347c6558263007e08f412986d3062a42d43228263061e224441683ad04461ca439f8db1166e3604609901d049e08ac19d82ed212a12fc67342539a3e08f485a8371061e02b41ca8891105a0eb411187290e561cfc6d88db5166e3604609901d1c4e025c2a68dbf04a616e438b43ad99be335430c8cda87473f746b5430f98c20f6c0568d1f014a011406980d70822068c12190cb216a20b401f830f1fde1cc438687791a2e35241b9cddb1ad50c3e0568d1f07b60c3c1678893219605e40884319a03a0eca187c2d5216908768f78b171ef6316a056cd1f0226090c10e8319015a109c187849b1cc10d8e42182e8861f040468f811306c602b618c8d1f04860874056893902260c3c32290cb216a3f8401c8373241622044488d9f1a2e1ca439882d10ef20eb407583a30a4a357a1d6cd6b1006305a1b9cd1f0226090c056803906323f8485a830f0c8a432c1b882230e5a1f5468b8373071b0d9c2484373807242d449c88931c5219fc329437185a2345a056cd1f0486087423680ac8633347c0898101015e0c641b1c41106b742d44168891170622da18ccd1f04860a860178f08843b0f6c890835b23721ab468f90cb01160f6c150821d212a25ba189c88b063220fa150cd1f00fe02148dc85d30bae08f43569121022e043c865808b212a22bc4b78b9506260c3420282a10a3e170a1adc08b083e013c78440ad861e02b425384a51e110c064d2891a815b347c089830f094e1294056828b0afe24e2056c4a5040e022c68f80ad12ea090c19290ca815b129422c8d1f07b6482c60a84d50c7e178c20384091a2e13cc27580ad0c8e185c180914c861f0c3c045831192de432a187c08b07b611fc4d28d1e84f728347e08a0880d701f403542278b0a0d6a0edc4ff12e9073e12c88d71f85049e20c8bf881ab0cb4197847e80fb089c21281cf011a089c1f6847108d615741ed80af01160a2c080858b03b62ce406a853b22c60f1429f85370966178418889671c7e01f40938d231752124c69e8acc81ab) (ReplayFast.packedGroup 6 0x34ac21787290efa36c40058cf1012a13ac731800d1ade150c66a804d0ac201b41da82330196098c11682290a520bac1768d0d033e07940848b9712de15541f2820514b1032e0058cf123f609747f48d67003a2c64606406d99aa2ef4652842f0e5a1f543948db11ade002c6788d5f00da087c59b826323f6430c7f48d671a8622042b78e28812b32945de8035001a35bc6b8800b041a0e7c11f83db19aa09140268d2b126a3dcc21781f102ca1ca41f386db1b62357c207852d1f2e3e4c59b82f104de03b43a48095020d00360058cf10afa17d428e91cb096216ba005cca5001635bc02c8d2b001a350c07485f51ae21464168817f02c2121411f824707b633545de80cb1ee10586074824702c105fe298852f0bc2458a0b0cbbd001635bc02c8d2b194a03a46b8842f0e5e1f2432282d10a3217d42c48677157a35aa091cfef18ad03a66b8800b1ade016447e8d6b001635bc02c8d2b194a0b44416830918ad025e39787c9074500360058d6f00b234ac65282cb1ae2003433b80971ada23f44eb91ee812f00340058d6f00b234ac65282cb012e030e33b8d7100b234ac6528247177a275c2174097801635bc2fa800d00b21914017817e801b002c6b7800d181a025c2fa837a814301f46fa4097801635bc0068c0d00b234ac65282cb06ce23f404b84110b62017c1748a0c812f002c6b7805911fa003460684250b62017c522400d994a35c428c800b1ade016469582cb0076025c1dd87290e621cbc395873f0df21f246da80e9133a028427084e50ae600346b688fd0c36153435d85e90fca1e2c20d8375018500366528d7107761ca439f80e90142359c006800b104235ba074c33b001a32946b883bb0e621be404b803b001635bc2d8841114d6030a006cca51ae20eec3958db50e5e1f24394873f0a32002c6b780591a560b2c2ef85f51ada23f42a684e109c626741b6861a801703a42b88ca50a2a315c01f8123001a34ac16780cb04461ca439f82550016219a006c123177a03a42b88ca50a2a0c541228d6d20421ca4396872b0e7e1f546da825504a20034131823b19aa099c2938fcd02c2177c2ad828c834b19fc6b841618b2605842a641238486329428a81231ad505161f4840e824732946b88c570fc21cbc3e48d2b05a20c42074cc571ae203a46b58ca50fc21cbc3e487310e1a0b6c01f85151bb6279c7ee40e99ae2315c65285150ae200ec04b82db1c4e0c040d281a9194a1f8439787c90e521e6c399873105b608344918d6b0c021ff40918dd51fba1c9c371912b0cb61ae431485c5028a03a40dd43118ffa3f74065824711f90c0665282db0fc200ec398870d06e50bfe21282a085f3357c6b680bd06610bbe72d8e2285ab19fc72d42b38566451a160ca3b143e0d0451a42b3a24a0e5c5a3429581160dbc4ba427d85660b92138c27704e1071e2c381c684db16fc2ea424f891216fc5bd8b9082830c4c0a0421383ee07ec4a941c98a2a2c1a0d6cf811925069e64890171a4503962de8e0d1d4503564818bd481972ef40b38c56813b2e3c6568b27185101b65de8ca519aa343401a82ed057201b4207406ba0b60bba02cc0d5019617c404e833500b21914121842116de0d9c035826b0bbe069c23680e4813b032c12180d500d606b40e4847f013a12a445641c981aa032c121869100d606b411d85f10bee027419c83830c5e3a82072c82d119224c2065c0cb01aa01ac04e40cb80d6247c06a824300d606b40e4833900be0394065826b05160c5438a9119179e28ac16b8e6d04020f820e4c0d5048601ac0d6826b05160cbc0e4871522322f3c16b8a0d12da01bc4a441c985d6035413580e5105a01ac11d82430bbe459c5d88d510e6a333a065c0d50056032a09fc42301b1032e0e48213048603541458d5d16de01ac11d826b0bbe44642528dc9019604fa109c24301aa01ac1358315039244648a341c980d6035404e8858830f0b6c663413f97de123c60440e58056035603581ab048608ec122828d04c6061c0e480d518ee32d45c78ae90e761de461487151022329206ac24301ca2dfc0d58243048a039411d828d04c6061c0e480d50fc21cc43bc8691177a1fe42d840e5830e093c0d58315027e0ccc072413f849e04fa0e4cce31972365c6f48bd6830f06ac06a828d056a3f9c1098263048a08ec121818703920b6c1368b7e8393338c6cb8bd719fa013457484dd0e7630743bc81c884270d241098fd1004a09f20e4c1c91ae210447e9426d830e08ec16d8c3304da0914078426d83560a341318ae90e761de40c382db1002315a109c2770bc237820c3c1ab051a098c122823b048631dc65a8b8f15d21cec3bc8801194905ce10682131911035612781ab062a035419a81730212364417c8b4682e703541938335049e0f4a0afcd6d19aa2ba45de40d5849e0c5406a83370b1a09ea06ac24f035603541218245062a162c1ca810915e20df41db8a2e81ab06ac127823b051a29fc13b8bff230e10ec0af8327065e0cb406a82ff06ae061c20e820909461b5a06acea101a9057e0d58a7f049e05cc0af831505ce2bc20afc1ab14fe08ec8c3828d04ae3cfc0af819f17fe093c26384c90c461a2c234417397fe06ac1468277056a0afc0b9815f0ab1093e252824e84a7149c134424f894e16c2125c4590c4908de02d85e484572d342f9835c83af)))) (q (q (q (ReplayFast.packedGroup 6 0x6b602c81a500e20224041859f0b4a0a2c01384710bee17c42d384110c3a26140d684450e8215440d341ad835a167c2d2828b004e17d423881a500b218744c285f70be2169c14384110a821aa40dc825b03ce069a0dcc5a70e8106b60d2805903530fa403841a7870628ac16181a6834b167c2d2828b004e17d42fb85f10b4e0a1c1ed841100b208f41f68d65032a14fc31d89d310f223fc2cd8a2b056e37420cac53f00b217c42fb828703d1064e02c824882ff1464184416da3f633e20b2cb971715058633f81c8828b0f9c3314133800e45340d64123807a3f6a083d0732252417c076d017000d03a60808c93180220cc69840cb8a66471c22e839e818321640c98a2a81332e449168488812f396c4d74095811625ba036c9750266084202bc39705ed00be01785b0807f022c6de400d8cfe365a005cbd30c8e2eaa003c095003a35bc652803f181a00e48a787290e621df437c80071ace109c60a856f018202641a283ff0ce204040d184810cee12e400581b908d611b40ed400b994a00746b7803f181a001c60a914f0e521df46b383fd0e621be40608db1012a04240058cf104c609cc02b8cd500d22cdc3d54007800e00746b78ca5007e30348a787291b62002c67891fb1c7a015c1a48d0d00da090c6954007803a35bc652803f181a453c39886f90e5236c404a8109001a20b46b6800b19e2350c62b840d068a359c8fd88171c7a098c66a833b18e20a04003859123ad01b600e8d6f194a00fc606914f0e5236c40068d6d001633c48fd881704c633542938fe280af0034005806d19e100fe0058cf1194a00fc15a80571a86005c68940579602329201fc00b19e200fc652800d1ada2ef48a887291b62015c2c38097038213ec27584f301d212c407680cb071103b6005884319e103a60e0800b19e200346b68217194a414c881810118f645146af88e507a9025e00e8d6f1ace15bc6a180e9012e1644652803f177a00d46b88ca515ba35aa04bcca5003a35bc01f800d1ada2ef48a8872d0faa38a46b84057801a002c6788fe90f5a025a01fc00b19e2029c00e8d6f001a35b410b8ca50226011429581a318ae00fc55487291b6206dc0de8057005a046c4718163047a449c1218cd507b634ac7e4831d028903a604a8108819708ec5de8095001a35b465282b522a2156c394828d1b62025e131815e812b00346b6800b19e2329404b8bbd012a0cec06583491a1a315c16291510e521d3414b8d70819700740058cf10bbe329404b8bbd050e47ec6b78d670ade00d46a181a5072102562ef800b19e238f434c8094812f0a2c2ef800b19e20a1c8fd8095014e14ac2599032812b00746b78d670ade32946068c1523a90076006805911fa0072036c26304e6057a00ec0e9012a01b40068ca500b234ac0058cf1003a032c506809705f203b42dd824904b60a747e140ed994a025c02c8d2b003a032c0368a0d001a35b4074800b19e22ffc057823d19aa47b47e48a1b07b60bb4686819f139e03b432e8f3881db085c13b846100ee25ba074cca5007e315a04bc0591a560034652882d0246002c678801d069234340068d6d105a1ca43958db501d2177c04b85210a9903a602c8d2b001633c4057800d1ada0a346b88273045e3352065c00b19e2329416582b91a860d24686401d80da00346b68ca500b234ac0058cf117fe15f48c78e3d05463f443ff80390e7a335400e82d11ae10076012801d00b228347e483db017a0f5468584f504f9025603680591a5600340058cf1194a35c447e82d1141a030c8c7806d001a35b465280591a5623f40058cf11ae20b4450680c3105a025427684e90afa00e4110872b1b6a1a1404b85b10cea12844f683871a85030e1ab835105c1025e2be85df166a0a1c26d801d1bca0f6c1ea80bc812b025401c80970d0a456204bc2170bbe0a1c1d98ed90a420e2a04ac2270afa029c8c78343166a19ac0b6406d801a016404a886f00d9025602c909480db00346b68ca500b234ac0058cf117fe02bc03681831e763ce48fd841d0072007439e920d1abe02f41588d7080db35c40058cf104e63354131864500b234ac5ff857d015e00346b68ca505a201b48c78fd1122200e41fa8fc90e520f6c6d8865d02bd01b602c800d1a5632941688d6d001633c41398645105a118403680950072025c1fa409580b234ac65282d1001633c41398cd504c619140068d6d17fe017c8b185b108461d1404a83f51f921ca41ed80bd1b6240c40af4095801633c41398cd504c600344168d6d194a00d46dd8bbd07b640c405e406d80b234ac65282d119aa19140068d6d001633c40579215096a357401c8fc905f209241ed8634801b002c6788ca51ae2003432282451a560b44135806d0a3a030c7d0406d9ade32941228d2b001633c40068d7105a201b404a86031a1a182c39787c9075e19dc33f8d4306922e7a04acd71194a091469582d1001a19141a5800b19e233d40068d710cfe350c1a184ca80db09ac0848d6f1ae232941228d2b05a200343228c0d007201b433f867b0cf2350c7c68d71194a091469582d11be21ca43be8543001633c430185ff1a1a06541a485bd1c7a0ff46b3406d9ade35c465282451a560b446068df10e5e1f241d7800d848e00346b8809509e614cc29a806d019502561358245047e0252065c2451a5502565de8ca51ae2) (ReplayFast.packedGroup 6 0x16c1438091014a05d40b880d309f20d1c22f80fa80e302dc2a180e28067004465b8007006601d418a80830516009c00880bb00e2011402d83e9014a449c01680d302c6046c63681a3059e238a05dc01101760f8c11e8bd4817700cc02185430022177c6cc88c510b500ce0088d39196e02ec11d803281770f8c1218bd480670044670824317aa00cc63640758022360c2928cb7010602dc2a180e310d2177c03a4033802200cc2ef81871b3102ae003808380020604135803b002236546368bd507c63bf415a82cf1a7208ec2ab8ce0807709ac01d4077a40a31da01dc243000e004401d914d06a900ee01d80770022000401e82870bbe020c65b8ac318fe47ec5a5408380761b9403bc01107b602f490091b322820a2c0008fa308320d7c6c982cf0272431c0b180bb1b5d00ee00885df000200ec00391411f4647ac56d872b1b6a474c11e83c880770a1c000803b00ed01d61d28c6c807700442ef803b196a36548ea856f23f6362a01dc0830a1e00ec590872d0e561f546da91d30a9e13842ca8074810732dc28480ab0fa636d48e98082815732dc6f791fb196101de00885df000202ac01d8cb500ee31fa055c0ab18fe33ec67c850f16422cf48ea40ab80ee32d46a58d9480ef01dc65b83f9013b149c041c23d18ed01de28790250e5a1cac3ea8db51bce474c03ac23d19c1000600080771801000660e8c0d17e2146c04e82d101060004080824716ea08fc03a804d17ed020e18a8082800300041cc408398022fc460c8889010500061318c0d17e2146c04e800116ea02ac122823b216e0a6c5fb40ab84c600045ba8c0d17e230045f3844d182d00066068bf10a3602741218247047a300460c8bf717ce0b3c7f785270e521cc46d8870d000208b204ec0ab00ee2224123809c80ef090c03b40ab813a091c04e8243183230045f88083981a307428b804305a20fd439787c9010502765ba80771802059c5f34083983a3f7460b4077848a2fc46068b75183204f4391405f802216c200ac01500560f7c54c401584c6017c51a8315172e09fc02f809d153208c414f8153208e08143568077002a02ac6534077a08e1ab4118815306160a7c03b8083021502764d0846f062d017e13f89f11736017c54c408986f247b2041c25f0c22092202fcb9704620c540a9830b053e017c76e8e5a80bf391c1a380f500ed00ae015828713e100ae02f802b172e2a6418a8b9b15e607dc09b808300d21dbc0ae87b909a628d2041c1531c8e392c58990ad1db9017e145894e805711bc54c4011805600e4135882d000e020c00885df00b20ec45d787731dfa36d457d402b8056020c145805900be109406b8421011e0ba402c8b951515020e008826b017900ae015826b0022347a015c5f50022001c318882d125a0164378873300562ebc58b402b813a324a008c01100b202240088059233a00ac2fa8248805700ac008903116a614ec806828b00b2342c041845f195617dc07f850c81070044015805904d602248ce8d0b0be217dc497824920622d4c0418a8508be04b44c284b301ed02261f4808881ef075c692408980e2467422d8e5c8023004411e801107d2173c01585f7010615e404481a90cbe107c2d94089811209ac31e8059211617dc2e78011010615e41f4828b01ee46ec1fb848d241103de2e7801101061aa4145802b004e016421a80f7027601dc022845908ba03fc4158985057644cc0d38aa5126503fe17485c906990226008828b07d2117c655408387d21074227823680230164135824900222d24227853f20ea09ac0158059050e17dc0ca850d1bca3f0c27b84ed0b4a2e8c041834d11ba127c33a40839692113c29f90750b9e0a2c8a182c3141a02248dd81dd01fe391c0414089858628340f08089223206b207fc0d905e607545fe4083810602268b38b952069020e88c89a11ab500462fb805900e20a1c7e18089002211cc14580270b9e016404182b5031a0b0a041c6a900b20f9c5d18083051603641ed802b00b203fc5f6890103a903fe015805912022e52008c28b004e022402c86a900e20a1c7e18011237603dc07f84c1008e10848a140ff80b20a2c015808300e20f9c1438fc301120f1401386a91746119400891bb03be391c07f81a30a0e0f6c02c81bb000e2e5464a8c4a83770f6c0dccefd000d03fe15a82c311ba0e0a008c5cf0056020c04486a900b20f9c5d18071050e3f0c6f283c307b603fc21a9143058615e43548287005617f402c8a0d037228ac6fb822b1c060c0c34e8151040200420dcc0590359022602c8071050e3f0c1f385cf1bca00ac782841d087e0c1404491bb03b20d941729019058628ac80c83cc811300ac04183e707b6016407f822b01120adc5158a0d035b06b477e855e835b328c64f8c90835301642748494834b2d4c038412d8b4e0164259834c810701640d280830a7e06a2044c05905c1020e2fa83ed0516009c2d2859f034a13d411e8c810c7604b4044808312de016420882bc834b022404185f70be2167c2d2828b004e0164222843705c9022614385f70be217d42cf85a50516009c02c808f00e20fb46b2853f1231020e2cf85a50516009c2fa85f70be201640d28071035a10dc041863b07d23202041c5a50b4e167c2fa85f10bee0a2c01381ad034a1d0402c80710112020c27e882b104a009459a83e903f1)) (q (ReplayFast.packedGroup 6 0x2b742fc403b87b602b468580f30062081c0ce803b0d461aa432083230bca06dc010403b80620f6c05680d108b20b1a018c243011a091c034828b0062006401d80ad0c6a48548b1914a8077044c1428041179a091c04680690032012c01d8d0b017900ee12380410822044c0008071011600ec25880751b7e371c65b82d51971012e123803110de4254046803b0226017408b810f00d20064020807f010a02f44758635242a012a03ac03b0116044c1238041082200040388dbf0202114c5c18cf919f633f416a844680e3040469c8c931a6e33b42848b8280bb022c19e8140809704a415d82e52032063c10140418082091c03480ad003101061238031011a18d490a886f0226010414586af007619140038001050a012c16191fb09ce01744258583083203ac6c9405da0721242025c1130516091c018808d0c6a1abc70e823d01160a9460a80e92116284a020c28b048e00c404686350d5e044c020808d048e00c41b38635007619148a6920b047a387490a85830792149c42582d100720ecc1fa872f0f920bbc7ee8d9280830d9c248803b88da00c60348041054200640898031009601748a6803a80bb022c5ca896f094e2402025c4a900610106252803080770a2c0848247022600c40808285094e00ec64b8c031a5a146c5c1883319da47ec6994031811a022c018803fa3e211fa018c069011600644b780308077152c2a4828501160a2c080841313f207cc2df8c9318021f9c7a780e9170647ec6764031848e00ac0b58d3680330064018803a807b31dc1298cb48063023412181130056022c142803f142225cc4f881330b162e1200cc031007600f400c808d022600041938247056a001c015808b050a08f4042807f053e47b4016882d143e024c025841900823b741b684b51475012e0038dd106d60d6201ec007011a044c000803d064e091c15a804b08223b2c11e8c771afa32d412986450029012e003808d0226000401e8327048e0ad40458285047a012c7658d7d12ea31dc65a832504a5012e1b3802b01161064020c973017227c201dcb8f1fb2001a018c00700623f645c74033859e2dfa018c08d022600e412182470062001c045828b047a00cc63b8cb51926268432282530822184c2c14033811a0a14089800106ce001c015808b0e8601044c380b914c900c6018808d04860b0c4ff403197622e3c0038bd705ae3bf2015c28b021100363008cb2801732e45c78c2900963222004c26b050e002418a8fc5001500260048d37196a00446ca85150516177c6cb82d10c161cb43ea80311b1647ec67c857107a246942088d5120a6482a005c00b0cee003400480110bbe09ac14382431b2a32d45e98035072215bc2b8816d1b15003600586cf0cee0024008828b0bbe09ac1438d95196a17ec6d48d37212a129c4a9821313ee292452c803306420fbc1c9859680170024008828b0bbe0a1c1cc8d95196a14540058d37048608ec5e98cdf006a2bf439687d50062362c8fd8cf90ae20f441c8800d1b5246a435b895313ee099433980b7015500360048d8b23f633e4145800d12a627dc5248a690d7e10b41338fbe801b104400880090daa17ec60d920a80170a2c1cc801100161b548d485fb001a11e423d84630056447c030400d85160e6400891a9062a002465a8d950a2a003411a8b951b5e0ad4305872d0faa00c424481f70067038438d8ff2806300440048d950bbe0fbc1c98dee801b004418a8daa801727dc52d828b12a6002465a80111b2a02ac35f80b7001a3ad2004c287001202ac0058009051600c48298ba7000d00c600580090b1a06e2005c00b0076150c18783db006601745d08571006101760048007008600cc14580270bbe0114900805b048608f48938b1702c61cc4386805d0346163c0388ded005a104408d8aff026a30ea038c1fd014646ac24181a480bb0294798403b8a86002401d804184862eba01dcbcf05b630fa018c009000e010c01985430516177c5e78ba102c22bfc4559118801700242a180110062029c7f484f300760f6c020823d0476001c1878495179e40d402183e3039e002c1688bd102fe050a020c54300623e740088041007647ec004803300ba090c0d98aa90e621de40038c3f179e0f8c7048ddc80bb150c0188f9d1fd200444b48cf523660a2c02085cb0daa09246118069060d00ee01880a71f3a47ec01d804100e2090c6f6841100b901c600480330bbe06cc5548cc70e6233745cc877920ce001a020d0cf0b1900ee004823b0076010202ec0090083001c5d78eca8077150c0188011047608f47ce89691fd2172c36a8cf5236613cc8fd80090516104406c8661124e06f40db823920a60ca402e8c531b1100c605580098012000401d8b8f006200cc00885df000e3e8c1f1820b09c22152004cc290012090c11d8b8f000e01041ce8071016e004443485df18ee083c02683c10e6a41f48e982f50862051c13181bf0f9e23e48fd811f0dc6027c63f4009800e002403885df008201dc208807480ef0114038803300220a2c2ef81c5207623e463e820a8013001c2a18b8f0bbe01c40d9801110d2324c0b382f518ee455c1458009082223e406c90530152334440b81bd193a3d0c36786d112e200ac1438abf1ac900265c78071002221a40b383a90012112c65c4075847a01da038c5430e2a01c41ed828b008a) (ReplayFast.packedGroup 6 0x17453d828914f1027e04f845b19fd027e1ed809f07d602bc2088012815f001c02c82bb1afa3b2c14c409f87b6004402c800703260f9c15d809f0b6210443278ecb02d1027e0c980110ace1a44050404980b200742428248807b018c2e8401d805200448b180650026107c11e8247003a10ec818401d8026104402c8061003a2ebc8a48ecb01ee00f2020c01100c900a62588013802600a40ab80110002017c1238059159e010404f80bd1f6e117c0274041896a017a014c01108e20352009c0110d022b3c009851d015e03940744013802611c402c80110026017c0148041159e1a040328249046222ea020c01100b21abc2f08048805313c40088059019a0922009c05f002612d4033401380220004020805f005203e400e8059002640d2014c0590492007420a80f9017a24a48ce8b490d0a1a2c0148433093a46840c240f9896a027a030cf3f00c103de65a8417192500c60fb80308017002c65b400380064142079c003027d03be001817a81d7000c26b40e9800605ba013c02703c50396013857681c7000c0a440e1800606c206cc00303a9035e001868e81ab000c23340c9804e0322069c00302210016013800481a3000c35940cf8006052a066c0030cdd031e013821a817f000c6e040bb8006197205cc00304f102be0138464815b000c1ec405180060142055c00314fd02a60018394814f009c30e404980060122052c0270599027e0018dc88133000c6d740978006093204ac0031275024e0018d908123009c2ee408d804e24fa045c0032075021600181828107009c0cc407f8006461a03ec003036901ee001905280ef000c81b4075804e12da038c02708ad019e00180d880cb000c14640638006082202ec00312b500b6013802c8097000c4a440438006254a01dc00312ad00d601384448067000c4a740318006251a017c00312a1009e00180268057002451b402188e221c200cc6d70c41000e0d5804b051600ac0018007004200c40198b170e621de400c816717ae3774208802f1c01006600380330a3600ac1428001020200645c18c3b015e47ec01d401980620a2c0158019187e0f6c208804106bd0066019804b051600ac0008003000e00843a18ecb003200d2019c003004200c4875402b804200c402e8b8f006600ac02e803101da2e3a015c007006201745c7804305fe2f5470e8003004200ac2c88d9f064a1cbc3e48b7f059e137c5eb405d85fe000c00380210056059c01b8c290a3600d46cf872f0f9231a402e8591063e44ac637405d8042000c18f80210006059c0768c288033104401740138e2a1c4461f4003800e0404001882d00ea006433b80310006092489a8285105a022c08083db015a1c54009853f00ca0f5c8ce8429082201c40ac8001164a2e0c88c9081174100660188003049244d4142882d0116018c00c83db015a004c29f806507ae467403890a502b22c9404b40198116018c0018031050a260c1248225105a001c010802b0202006403d89a300ce1bb403e836f0e5632dc25e805c80c700c40018249050a20b4003810100c601c4009807580320cfc03d4013815a004c7e14071822a04340038411018e033403383db015a14fc2148827025621d2033c1010fee0062031c4b50062000c1248225050a20b4003800116de018c1b3802b011604044b580530cca16fc7588e9508322a6c785876280c7012c0188b390042022c25a800300a625b403189eb1c7e42b4057887f0129018e416803102022ec464e911916ad012e43580208007150c015808b050a000c0258b2500e1012e00182850a8600ac04584a712d6014c6748978800700844358003004212d403a803103fe046407781a316de0a2c00082850a86001c025836700ce011c1bc82590916018c08d870f026a1dec384870b10061bdc39784bb162e20844cd80be80eb022c41f4067806207fc08c80df238a0004003802b011626044c586c906a603940be8415095a25d2001c003175e012e04582e912d9000e1b384210042018c5d780b7000e00ac0188e1d00962e3c5eb8bd5162e1cc439787111f2a1c343e48591023e000c0c484de80972ebc14285430056022c033804b00e3014c33e896a80cf32dc0338d9880c708fc435806280cf040428c83a680c700c40808b7f185230cc637804d0bd501762df86c9035e407a025c4b5019e0a5201dc101185231b44178c66806b00c406a40218062324c01d8021206a00c45d58c930076008400383db1a7600d4015828b175e088c39787c9202e10440208d390b2244ac69a404181f204c201dc51b000d00865d780311756324c0108ccb047e34dc39180068043324c0188bab02022ebc848401385160f6c01d80410096081c8fc819100ba043403380311f22130c009815b00c6008483090b10d39019e01d828b07b6010411f804b040e064402e810d191a00c4142868923c6019c844907316e2129c27783250529017614583db0062081c34486111c3e046490b871c80970f6c01d80410116064423f40418c6e402401d90f30c8a0f6c018828b03223e44098905f1b0a0104015908920e644a42c882d8808300c41ed803b0c6e40240c88f91020d00ee1ed80ad007621c4018824880770f6c0568d0b006240d40458bcf007611fc84583cb042a0564142871505a203b4168808b12ce00c401580070132014c1d58591049e))) (q (q (ReplayFast.packedGroup 6 0x2f204dcc4f193a0b6c0c5408386f2012a03cc081010e15d404181a10135019603c8c9900ca34fa04dc2df056e012a045c2e50115023e5d7804a81170aec0254075858601be174804b80ea11ac03a804b08da2832025c9ff009601d4037846f12d901d6504807512da02940258d89015627bc7e290930c6e0c5482481d1023a408c01484b5145603041b38013038602dc06487010136240a03ac04b1412004c8118fc501560d9c4f7808b0052216403a884681170c540fe847502a212cc0678846807f009401f407594c6411a02dc10518f100be4ba802f145a01bc52240518bb60172012c051004a10441ed8f81000d0146121802508220fa41f583db00a2001c0118cad0072149407b826880a30fac65a40418556316a01ecd391b32364c46282d31fb90096047803d07d20094121805d1e7e001c00083db026611c405291df0d9202646c68234807b019c0e08045011637b4051823d00ba0a0c3558023048646c40338007014e0f6c7c08d4f096a0ba42b24025802611ac00fc05900220174020802500a210ec0798001007a007c16180d880a3016406a4041808200f602c82e90023004c23580130cd21a44008805d06ce162c01e805b047a341481880bd00a1016e02082b500be1044008805d00b2001c03a8ecb00b6324a03ac05900b640d2008c01308da01741398bff002202bc02c88a301763f441a482bb000e027403a8db2815f01642dd409d8022228c02c80bb0aea3f4400a8349017a10ac4b7405b802611b422c80110c4a02f400a4023800e32e41238cb50a160294614914900460f6c68e854b00b647440b18179175e3e9c6594023985232e41238cb5014a02bc011809d196e23e42c88e870b1a39a2057c247048603da04ec247013a32d2011d14900b22ebc011409d813a1bca056d20b202d02ae131805c814f017c0128066806b16f41364009801200d2052c0090211028600480e08137002434f40978012104a048c009017d022600480ac80a300240284085801202aa03fc5130eea1f543bd86fb0ee21cfc20c851102462b847d291cf02063c6203cc83d087232fa014c367005100b6261802c805300a442c40758822073402f406585b6312a030c419000100d62ed80fd04623d0421d91c300fe071c0598bc3177e00d42b085ba806b00d415480a680bb0024032404f81be381a021c029096a0d9c25880030922025c000402988e212c4014824300520cd402c8a6301ba12d443986670cd60cbc06286cd0c0a0cdc33b84a700c6013c22e82c9000e017415f89bd01362f3c1c983f31c1500a60e98013005211ec021405d86d2353c495404f88e2039a024c17701d5010e02c804e802300442b6403d8022458a014c477002500962578012803f12ac009401da416001c1f18e00803312d423a846f0666006418a814f04f500660bc8245179d004e00c845b00321174009801f003a006402c858b08be00f401280af20f60592012c58b0022007c00980530052009201ec0110212006402c8a3512f2296402182fb00f2285c6c389f6805307bc0f58042804b04242c084d10e2e39ec3da869b0a961f645308b5b0d05004e2598012803f007c02c801d0d0e0ba200fc01f00b21a34174801c803f004c2d080190b520294008806501221764066801f08ba012200fc45b0031007600980190962007c00880410786035a00cc0190052017200dc0110b8d00660088065003200a400d80110b11006e00d8059003a00441248b490b76006484a80b91e8211d415a80130822193c0308dbc803711c400cc0190052004415a80130822016400e802516923cfc8b180bf090a006c5cb864e804b00a400891630091006600c8cff004a00440148013014212cc1c34025802200a45e58059010a00940cd846101ea095c2a286ab00ea09248c1808f00790216008802922c62f2c36b8059010a190c27b91cb049202845df8379025d021601480590112240200cc0110052458c5e586d70026016407e85db1e7e031c39e851d0806006403f8d050492030c05a829f0c41006600980fd0bb600a40088bcb018e13ac79f808500b20064050867506f20d3206ac2e9003d00c60f68030815f0b0402940858936004a018c1fb00610176008808500ba007a042c011083e16c200cc2310031010602c80110b8e0074124801f010a01040108f3e810b00442e3805f010a283402c80f7013f1044076405d8876019200fc01f0d220172042c059175d017600f874100bd007e0098011003e11c4050401f89620214003851d00222f2c8b1841100b20b0c04f80d5055e007c1ea80bd015e017206ac0850a3a01641618d0b017a01742009167079902160088bcb013e43dc2d691591f420ab406a801100b2028461b86371a8a021206ac0111796027c8ac8fa1055a01641618d0b0b8e02f44ff40cb98a6053462540af80b211b400a8c931896320c692409f815e11bc04f800701960354506805901d213a428e80f701ca112477e40e9813e001c06a8173015e004402c80e51a7634040e68c4b08b212943018fb3225a03a412085ab22be34dc2b581251a5d039602c89851342342c05e848503ea14d418640d588da02ba065c059057502be057809f01aa007402c82490a3a032a06ac09f0026007402c800705760174208901720bd02be04f8059233a0aec02e823f01790176008858b146e) (ReplayFast.packedGroup 6 0x894048801112e6284451c81f3224a3e0c7ac40118022025a013c005003a0054059896f04921844012c03900be1154163806100623a32010c005008a25bc02f847e800b11b400280430125001601080051b7e008e766806e800b011c0024021803a008c12480211a3d0076012823d00d2029400e803312e607cc013801507361d9c3898ea71462422c1c78a10804f007423680238086008c6de8092804728d451d8e9700a6009c2b18af2803b091c00e80a50a96008c01d8097005a129c53081cb12de08f401180a50a9601dc02f80e300b60144037808b00922ca412f808900aa2a8a016c045007e25ba011c46d0086024c1238043004601dc11e806900de0d9c01680830082396c6df404180460104032825f1c7a13cc04e402d814a018c026802d012a013c6df40058096001402e406586c20172011d0db00950026004805c801f003c011406386c6012a013c02700950186312805c80bf361c02e405b9a0a017202bc10b00b90136480804a8093308c025404780ba43740254041a1be017201cc00f20bd00c614e804a805b0a0c02e402b801e325a014c27500b9007e0078b888037003c63b4019801e3262006c00f1959002e0078b8e8007003c64940018006000400684b500160c542368092801b002c0008315008a12a4001400b866e000c237801900020cb41e94003801e000c006800b056a00a464e400d803e000418a801b001e002c01c80038056000c021800c8057007c00083150006011200fc001062a11d423780310079005e00785828007002c15a80168003090c00084b3001602bc00084b308e611c4235800f0b062f6a000c00100160ad400180670081000e15a800307110006007800b056a0f6c11d801f0dd20bac2c180010059007e007800b056a08ec1ed801f051e374c0238473009a160c1f6806d0092109c37484b105fa0e1463a80b1005501360078b6f16f2307c6168c2b17be3094610807f0431007e00582b5008e11cc00f8389069e0174235838104ea09dc12b80630cd607940388558803f2dbc1ed800f056a1104642861f090e007c28986770ee20e1439f8b2e803f003c00f84408083003c42c8c9c80732c4464e402d801e016c5c9402b854e00b200fcc850c3e121c20c8804801b1ce4005c24300960cd4007804b062a028c193800d003e003c025836705ba1c54005401f8e2a007a00dc4a70089003600d800f196e001c007801d171e003c64e8cb90cfe00341e7401d801e32d2000c00f000e32740008c290526310a00dc04b05ba0d9c1ed800b801e002c0034011814a01cc7d580570075003e008800f01150046008801b007201645c080071b32007401540118022091415a80071dfa01042088011001e0b9c03d800700b20ad41f180ac808302d4008401b800e006c00ec011001e0b9c00882b5003900ae01c8e012109006e01c8245003600ac5e0818116ed00ae1228011056a01640568011048a00ac11d82b5007206cc55487290e9a145402c800f1822335c0cb8d11009a0cec09083a11ad2017471e8263013100ae62d818117d1006e015803900b23804008801b056a00e40d98aa90e621de4020402b803608ec1228011056a00e40d98aa90e621de43948db100ba098c574802b07c63f4c4038126805736c401c815e803708ec00882b5007206cc55487310ef21ca46d8805900ba098c5bf8ae918620f1c7e94017894e0e22008c04b18ca003e00b8011001e09140534017801e091400882e8800b01ac31b80051a89003e007804b0022005a007c05d0022006c1998327066a00e415a800f0371007e0528033142228e44b982910735003e02c831507b6011425380a1001e0c54022824b04ea067c00f8451089e079426c8270803f183c26a82708037004403a4017802e3f6406d40178072334c04d40118022007c03d841105ba02dc1b38017010a017c0158f81003500ae01580331d6628ba02fc011003e0b74122804b00f6104402c8e1d007206cc6cf87310ef200e40788c3f00831b74003401f811e0ad40088007003b405c208807a802300447ec801c8023004400e82dd0096091402c801f07c603c200fc0391c021b9200dc3db05ba012c00d823b003e155c1228040803b0044122801c803f336416d8c30803b004416e804b008200e40d9801b0476007c16d801d19b1007e16e804b0476010400d8c31007206cc00ec04d01560dda00dc03916fa0b6c5e24011800e00441ed8fd88023004441e801f00bd0046008801d0026129c00d401d800e00e40d98e1d04461cc43bc801d00c2206a00ec0390975004600881b9000e00e400e86e4808b02a401e4039804a090c01c804b01960194069846f008a01f42ba8367048e017407e8261017a2bca032c2430072007c025883d00bf0194625800705b606046024039848600e201ec2b3014900e6012803d08de091c01e809f08da129c02f8fe1056a03bc01c82230e5236c401780b912de453205cc05d04c611b4017823d01de129c02f82eb07922a04905403d813e055c12382b5043a1cbc3e48001000e004c7f086e5030200f41af40b5856a03b204fc2b5013d02666ba80991821016e654805b1975024e05280930886451c0e58dc2816702444b740999c4e33ca004c0a512de2e4404c80091cea42e411a40678962019a057c07b0b19029e161804a81470ccc025409da2be)) (q (ReplayFast.packedGroup 3 0xd9c01c8af2800b002411f82470a86000c0518665000a00f40378665014a0e1c0078155151216dc0318056801f00c472a4009800611cc001846f000a005400180a30012117c1714009800a0054009800f0012005c0084015802a451a008c00302e2028c0148011068e01e4258838c8013000c22f80088023000c0b88081010e00a42ba8347011a01e2004c0610179001623a8003800a2ebc001800580b200061228000800700142358003002202cc054800507b600740528b910492150c004801b006a2a22008c471000b00842538005014a0074013801f01a2004430891cb00321644252802e8023007c05282490056) (ReplayFast.packedGroup 2 0x1846f002600045d7800308de002411f82470156000c0b1800507b60f9c005801b001a001c0a28b37006e231a002c009047e091c00180a3001e199400280430c22005401e801100460552008c0a30049003e00482470006028c72380750466))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26598 : (runProg 6 (evenMask 217) (s26598,get4 s26598 0) p26598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h40 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),(R (R Z5331 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,(R (R Z6975 u40 40) u104 104),Z1900,Z1900⟩,(R u49 Z2920 49)⟩,⟨⟨(R u84 Z175 84),(R (R Z4256 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1171,Z5558,Z1171,Z1171⟩,⟨Z2295,(R (R Z7201 u82 82) u122 122),Z2295,Z2295⟩,(R Z3200 u46 46)⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨Z1377,(R Z6202 u82 82),Z1377,Z1377⟩,⟨(R u113 Z2537 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3395⟩,⟨⟨(R u15 Z621 15),Z4952,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6746 u74 74),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2739 113),(R (R Z7779 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),(R (R Z5354 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u110 Z1959 110),(R (R Z7038 u74 74) u82 82),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R Z2990 u42 42)⟩,⟨⟨(R u1 Z213 1),(R (R Z4292 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,Z5757,Z1265,Z1265⟩,⟨(R u110 Z2383 110),(R Z7246 u82 82),(R u110 Z2383 110),(R u110 Z2383 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1407 32),(R (R Z6422 u40 40) u104 104),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2594,(R Z7632 u122 122),Z2594,Z2594⟩,Z3463⟩,⟨⟨Z669,Z5019,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6786 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2787,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4060 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R (R Z5386 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2095,(R Z7098 u74 74),Z2095,Z2095⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z270 u22 22),Z4348,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1294,(R Z5951 u122 122),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7300 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z512,Z4749,Z512,Z512⟩,⟨Z1454,(R (R (R Z6542 u40 40) u98 98) u104 104),Z1454,Z1454⟩,⟨Z2645,(R Z7688 u98 98),Z2645,Z2645⟩,Z3519⟩,⟨⟨(R u110 Z717 110),(R (R Z5082 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1789,(R Z6845 u98 98),Z1789,Z1789⟩,(R u63 Z2820 63),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4127 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R (R Z5417 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u108 Z2274 108),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u15 Z308 15),Z4440,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1336 u82 82) u122 122),Z6090,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u49 Z2514 49),(R (R Z7381 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨Z562,Z4907,Z562,Z562⟩,⟨Z1496,(R (R (R Z6650 u40 40) u104 104) u122 122),Z1496,Z1496⟩,⟨(R u84 Z2689 84),(R (R Z7735 u98 98) u105 105),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3613⟩,⟨⟨(R u79 Z752 79),Z5161,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z6885 u74 74),Z1828,Z1828⟩,Z2860,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u96 96),(R (R Z5336 u22 22) u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1919,Z6989,Z1919,Z1919⟩,(R u49 Z2929 49)⟩,⟨⟨(R u84 Z183 84),(R (R Z4260 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1218 88),Z5614,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2318 u46 46),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u110 Z3213 110)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4600,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1387,(R (R Z6210 u82 82) u105 105),Z1387,Z1387⟩,⟨(R u49 Z2542 49),(R Z7587 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3415⟩,⟨⟨(R u15 Z632 15),Z4970,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6752 u82 82),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2750,(R Z7795 u122 122),Z2750,Z2750⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5361 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z1977,Z1977⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z4300 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,Z5786,Z1274,Z1274⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z7255 u82 82) u98 98),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z446 65),Z4700,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1423,(R Z6446 u122 122),Z1423,Z1423⟩,⟨(R u49 Z2607 49),(R Z7644 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3488⟩,⟨⟨Z682,Z5043,Z682,Z682⟩,⟨Z1724,Z6818,Z1724,Z1724⟩,Z2796,Z3733⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5393 u22 22) u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2189,(R (R Z7106 u74 74) u122 122),Z2189,Z2189⟩,(R Z3094 u44 44)⟩,⟨⟨Z282,Z4364,Z282,Z282⟩,⟨Z1298,Z5978,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7332,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z4785 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,(R (R Z6566 u98 98) u122 122),Z1478,Z1478⟩,⟨Z2659,(R (R Z7698 u40 40) u104 104),Z2659,Z2659⟩,Z3542⟩,⟨⟨(R u15 Z732 15),(R (R Z5087 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z6850 u105 105),Z1808,Z1808⟩,Z2829,Z3774⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨Z1148,Z5484,Z1148,Z1148⟩,⟨(R u108 Z2278 108),(R (R (R (R Z7152 u40 40) u74 74) u104 104) u105 105),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z317 15),Z4460,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R Z6130 u74 74) u98 98),(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u113 Z2525 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3328⟩,⟨⟨Z582,Z4920,Z582,Z582⟩,⟨(R u32 Z1501 32),(R (R Z6670 u105 105) u122 122),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2694,(R Z7745 u98 98),Z2694,Z2694⟩,Z3617⟩,⟨⟨(R u15 Z759 15),Z5170,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z1853 108),(R Z6898 u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2883 u24 24) u40 40),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3911 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5342 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1924,(R Z6998 u98 98),Z1924,Z1924⟩,(R u113 Z2956 113)⟩,⟨⟨Z189,(R (R Z4268 u22 22) u86 86),Z189,Z189⟩,⟨Z1236,Z5639,Z1236,Z1236⟩,⟨(R u110 Z2331 110),(R Z7227 u82 82),(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u110 Z3223 110)⟩,⟨⟨Z390,Z4620,Z390,Z390⟩,⟨Z1392,(R (R Z6266 u40 40) u104 104),Z1392,Z1392⟩,⟨(R u49 Z2546 49),(R Z7594 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3432⟩,⟨⟨(R u79 Z646 79),Z4977,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z6758 u82 82) u105 105),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2767,(R (R (R Z7820 u40 40) u104 104) u105 105),Z2767,Z2767⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R Z5376 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2002 u40 40),(R (R Z7058 u74 74) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4308 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,Z5864,Z1286,Z1286⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,(R u127 Z3260 127)⟩,⟨⟨Z470,Z4716,Z470,Z470⟩,⟨Z1430,(R (R Z6466 u40 40) u104 104),Z1430,Z1430⟩,⟨(R u113 Z2622 113),(R (R Z7660 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R Z694 u46 46),Z5054,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1736 u42 42),(R (R Z6832 u40 40) u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2803 u86 86),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1045 u22 22),(R (R Z5406 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2224 108),(R Z7126 u74 74),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u108 Z3114 108)⟩,⟨⟨Z291,Z4400,Z291,Z291⟩,⟨Z1303,(R (R Z6002 u40 40) u104 104),Z1303,Z1303⟩,⟨(R (R Z2478 u40 40) u46 46),Z7351,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z4790 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1482,(R Z6598 u122 122),Z1482,Z1482⟩,⟨(R Z2671 u20 20),(R (R Z7715 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3572⟩,⟨⟨(R u79 Z743 79),Z5106,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R (R (R Z6863 u40 40) u104 104) u105 105),Z1812,Z1812⟩,(R u127 Z2841 127),Z3800⟩⟩,⟨⟨⟨Z156,Z4160,Z156,Z156⟩,⟨(R (R Z1154 u24 24) u31 31),Z5522,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z7171 u74 74) u122 122),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z331 79),Z4492,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1350,(R Z6158 u74 74),Z1350,Z1350⟩,⟨(R u113 Z2529 113),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3359⟩,⟨⟨(R u108 Z600 108),(R (R Z4940 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u32 Z1512 32),(R Z6714 u82 82),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u15 Z763 15),(R (R Z5317 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1873,Z1873⟩,(R u88 Z2889 88),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5349 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R (R Z7019 u40 40) u104 104),Z1943,Z1943⟩,(R Z2986 u42 42)⟩,⟨⟨(R u1 Z201 1),(R (R Z4280 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1259,Z5667,Z1259,Z1259⟩,⟨(R u110 Z2378 110),(R Z7236 u82 82),(R u110 Z2378 110),(R u110 Z2378 110)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z401 u104 104),Z4640,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u32 Z1400 32),Z6402,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2550 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3452⟩,⟨⟨(R u79 Z657 79),Z4987,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z6772 u40 40) u104 104),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R Z2778 u22 22),(R (R (R Z7832 u40 40) u104 104) u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5380 u22 22) u86 86),Z969,Z969⟩,⟨(R Z2025 u104 104),(R (R Z7072 u74 74) u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3056 127)⟩,⟨⟨Z256,Z4320,Z256,Z256⟩,⟨Z1290,Z5872,Z1290,Z1290⟩,⟨(R u110 Z2398 110),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R u110 Z2398 110),(R u110 Z2398 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z482 u42 42),Z4732,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1443 u96 96),(R Z6490 u122 122),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2633 113),(R (R Z7671 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3503⟩,⟨⟨(R u110 Z707 110),(R (R Z5076 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1771,(R Z6839 u98 98),Z1771,Z1771⟩,(R u63 Z2808 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R (R Z5413 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z297 u86 86),Z4420,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1307,(R Z6026 u122 122),Z1307,Z1307⟩,⟨(R u108 Z2499 108),(R (R Z7361 u98 98) u122 122),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3317⟩,⟨⟨(R u79 Z551 79),(R (R Z4798 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R (R (R Z6631 u40 40) u104 104) u105 105),Z1492,Z1492⟩,⟨(R u84 Z2680 84),(R Z7731 u122 122),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),Z5136,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z6872 u105 105),Z1817,Z1817⟩,(R u127 Z2850 127),Z3820⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4180,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1161 88),Z5543,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2286 108),(R Z7186 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3182⟩,⟨⟨(R u79 Z343 79),Z4556,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1366 u31 31),(R Z6186 u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2533 113),(R (R Z7471 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨(R u108 Z611 108),(R (R Z4948 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1532,(R (R Z6731 u74 74) u82 82),Z1532,Z1532⟩,⟨(R u113 Z2731 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩,⟨⟨(R u15 Z767 15),(R (R Z5325 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R Z6931 u122 122),Z1886,Z1886⟩,(R u88 Z2903 88),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R (R Z5332 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1901,Z6979,Z1901,Z1901⟩,(R u49 Z2921 49)⟩,⟨⟨(R u84 Z177 84),(R (R Z4257 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1181,Z5581,Z1181,Z1181⟩,⟨Z2312,(R Z7216 u82 82),Z2312,Z2312⟩,(R Z3201 u46 46)⟩,⟨⟨Z364,Z4580,Z364,Z364⟩,⟨Z1381,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R (R Z7581 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3397⟩,⟨⟨(R u15 Z622 15),Z4965,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6747 u74 74) u122 122),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),(R (R Z7780 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3980,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z889 u22 22),(R (R Z5355 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1960,(R (R Z7040 u74 74) u82 82),Z1960,Z1960⟩,(R Z2991 u42 42)⟩,⟨⟨(R u65 Z221 65),(R (R Z4296 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,Z5759,Z1267,Z1267⟩,⟨(R u110 Z2384 110),(R (R Z7247 u82 82) u122 122),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z415 1),Z4684,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R Z6426 u105 105),Z1410,Z1410⟩,⟨(R u49 Z2595 49),(R Z7633 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3464⟩,⟨⟨Z671,Z5020,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6807,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2790,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5387 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2096,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2096,Z2096⟩,Z3068⟩,⟨⟨(R Z272 u22 22),Z4352,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1295,Z5954,Z1295,Z1295⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7321,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z513 15),(R (R Z4752 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,(R (R (R Z6543 u40 40) u98 98) u104 104),Z1465,Z1465⟩,⟨Z2647,(R (R (R Z7690 u40 40) u98 98) u104 104),Z2647,Z2647⟩,Z3524⟩,⟨⟨(R Z718 u74 74),(R (R Z5084 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1796,(R Z6846 u98 98),Z1796,Z1796⟩,(R u63 Z2821 63),Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4128 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5419,Z1129,Z1129⟩,⟨(R u108 Z2275 108),(R (R Z7139 u74 74) u105 105),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z309 15),Z4448,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z6098 u122 122),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u49 Z2515 49),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨Z565,Z4909,Z565,Z565⟩,⟨Z1497,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1497,Z1497⟩,⟨(R u84 Z2691 84),(R Z7739 u98 98),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3614⟩,⟨⟨(R u79 Z754 79),Z5162,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,(R Z6890 u74 74),Z1834,Z1834⟩,Z2870,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z5337 u22 22) u86 86),Z811,Z811⟩,⟨Z1920,(R Z6991 u122 122),Z1920,Z1920⟩,(R u49 Z2930 49)⟩,⟨⟨(R u84 Z184 84),(R (R Z4262 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5615,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2319 u46 46),(R Z7224 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u110 Z3217 110)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4608,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1388,(R Z6222 u82 82),Z1388,Z1388⟩,⟨(R u49 Z2543 49),(R Z7589 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R u15 Z633 15),Z4971,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6754 u82 82) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R (R Z7800 u40 40) u104 104),Z2753,Z2753⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z939 u20 20),(R (R Z5362 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1996,(R (R Z7050 u74 74) u82 82),Z1996,Z1996⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z4302 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1282,Z5828,Z1282,Z1282⟩,⟨(R u110 Z2388 110),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z449 65),Z4704,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1424,Z6450,Z1424,Z1424⟩,⟨(R u49 Z2609 49),(R (R (R Z7645 u40 40) u98 98) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3489⟩,⟨⟨Z683,Z5047,Z683,Z683⟩,⟨Z1725,(R (R Z6822 u40 40) u104 104),Z1725,Z1725⟩,Z2800,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R Z5395 u22 22) u86 86),Z1023,Z1023⟩,⟨(R Z2212 u44 44),(R (R (R Z7111 u40 40) u74 74) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3096 u44 44)⟩,⟨⟨Z284,Z4384,Z284,Z284⟩,⟨Z1299,(R Z5990 u98 98),Z1299,Z1299⟩,⟨Z2454,(R (R Z7336 u40 40) u104 104),Z2454,Z2454⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u15 Z524 15),(R (R Z4786 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1479,(R Z6578 u105 105),Z1479,Z1479⟩,⟨Z2664,Z7702,Z2664,Z2664⟩,Z3543⟩,⟨⟨(R u15 Z735 15),Z5093,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z6854,Z1809,Z1809⟩,(R u127 Z2834 127),Z3793⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,⟨(R (R Z1150 u24 24) u31 31),Z5509,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z318 15),Z4464,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1341,Z1341⟩,⟨(R u113 Z2526 113),(R Z7422 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨(R Z587 u44 44),(R (R Z4937 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1503 32),(R Z6706 u122 122),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2700,(R (R (R (R Z7748 u40 40) u98 98) u104 104) u105 105),Z2700,Z2700⟩,Z3618⟩,⟨⟨(R u15 Z760 15),Z5185,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z1864 108),(R Z6904 u82 82),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R Z2884 u24 24) u40 40),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5343 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R (R Z7002 u40 40) u104 104),Z1930,Z1930⟩,Z2966⟩,⟨⟨Z194,(R (R Z4274 u22 22) u86 86),Z194,Z194⟩,⟨Z1239,Z5648,Z1239,Z1239⟩,⟨Z2341,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2341,Z2341⟩,(R Z3225 u122 122)⟩,⟨⟨(R u88 Z391 88),Z4628,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1393,Z6314,Z1393,Z1393⟩,⟨(R u49 Z2547 49),(R (R Z7596 u98 98) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3434⟩,⟨⟨(R u79 Z647 79),Z4981,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z6762 u82 82),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R Z2775 u22 22),(R (R (R Z7821 u40 40) u104 104) u105 105),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R (R Z5377 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R (R (R Z7061 u40 40) u74 74) u104 104),Z2015,Z2015⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4310 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z5869,Z1287,Z1287⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R (R (R Z7272 u40 40) u82 82) u104 104) u105 105),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,(R u127 Z3261 127)⟩,⟨⟨Z471,Z4720,Z471,Z471⟩,⟨(R u84 Z1434 84),(R Z6470 u105 105),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2623 113),Z7664,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R Z695 u46 46),(R (R Z5073 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u42 42),Z6836,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R Z2804 u86 86),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R (R Z5407 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2225 108),(R (R Z7127 u74 74) u122 122),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R Z294 u86 86),Z4404,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1304,(R Z6006 u105 105),Z1304,Z1304⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7354 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z4795 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1483,Z6622,Z1483,Z1483⟩,⟨(R Z2672 u20 20),(R (R Z7716 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3575⟩,⟨⟨(R u79 Z744 79),Z5111,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,(R (R Z6866 u40 40) u104 104),Z1813,Z1813⟩,(R u127 Z2846 127),Z3811⟩⟩,⟨⟨⟨Z159,Z4168,Z159,Z159⟩,⟨(R u88 Z1156 88),Z5528,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z7172 u74 74) u122 122),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z335 79),Z4496,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,(R (R Z6166 u74 74) u122 122),Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R Z7450 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u108 Z601 108),(R (R Z4942 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 Z1513 32),(R Z6721 u98 98),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2713 49),(R (R Z7757 u98 98) u105 105),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3633⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5318 u22 22) u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1874,(R (R Z6916 u82 82) u122 122),Z1874,Z1874⟩,(R u88 Z2892 88),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5350 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z7020 u40 40) u104 104),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z2987⟩,⟨⟨(R u1 Z206 1),(R (R Z4282 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1260,Z5700,Z1260,Z1260⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z7238 u82 82) u98 98),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,(R u63 Z3238 63)⟩,⟨⟨Z406,Z4644,Z406,Z406⟩,⟨(R u32 Z1401 32),Z6406,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2551 49),(R (R Z7615 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3456⟩,⟨⟨(R u79 Z658 79),Z4988,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,(R Z6773 u105 105),Z1659,Z1659⟩,(R Z2779 u22 22),Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5381 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2027 u104 104),(R (R (R Z7075 u40 40) u74 74) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3057 127)⟩,⟨⟨Z262,Z4332,Z262,Z262⟩,⟨Z1291,Z5879,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7290 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z483 u42 42),(R (R Z4735 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1447,(R (R Z6506 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨Z711,(R (R Z5078 u22 22) u86 86),Z711,Z711⟩,⟨Z1772,(R Z6840 u98 98),Z1772,Z1772⟩,(R u63 Z2811 63),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R (R Z5414 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z7134 u74 74) u98 98),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z298 u86 86),Z4424,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1308,(R Z6030 u74 74),Z1308,Z1308⟩,⟨(R u49 Z2509 49),(R (R Z7363 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u79 Z555 79),Z4816,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R (R (R Z6632 u40 40) u104 104) u105 105),Z1493,Z1493⟩,⟨(R u84 Z2682 84),(R Z7732 u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3593⟩,⟨⟨(R u79 Z749 79),Z5148,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z6881,Z1818,Z1818⟩,(R u127 Z2852 127),Z3823⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4184,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1162 88),Z5547,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2287 108),(R Z7189 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3188⟩,⟨⟨(R u79 Z344 79),Z4560,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z6190 u82 82),Z1369,Z1369⟩,⟨(R u113 Z2534 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R Z612 u74 74),(R (R Z4949 u22 22) u86 86),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1533,(R Z6735 u74 74),Z1533,Z1533⟩,⟨(R u113 Z2732 113),(R Z7770 u105 105),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5327 u22 22) u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1891,Z6960,Z1891,Z1891⟩,(R Z2906 u104 104),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z791 79),(R (R Z5334 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1912,(R Z6981 u122 122),Z1912,Z1912⟩,(R u49 Z2926 49)⟩,⟨⟨(R u84 Z179 84),(R (R Z4258 u22 22) u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5589,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2315,(R (R Z7217 u82 82) u98 98),Z2315,Z2315⟩,(R u110 Z3211 110)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4584,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1382,Z1382⟩,⟨(R u113 Z2540 113),Z7585,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3399⟩,⟨⟨(R u15 Z630 15),Z4966,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1549 u96 96),(R Z6748 u82 82),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2744 113),(R (R (R Z7781 u40 40) u104 104) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3986 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5359 u22 22) u86 86),Z917,Z917⟩,⟨(R u110 Z1970 110),(R (R (R Z7043 u74 74) u82 82) u98 98),(R u110 Z1970 110),(R u110 Z1970 110)⟩,Z3018⟩,⟨⟨(R u65 Z225 65),(R (R Z4298 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1268,Z5760,Z1268,Z1268⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z424 1),Z4688,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1413 32),Z6438,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2597 49),(R (R Z7636 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨Z676,Z5027,Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6811 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2791,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5388 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2107 u42 42),(R Z7104 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3071⟩,⟨⟨Z275,Z4356,Z275,Z275⟩,⟨Z1296,(R Z5958 u74 74),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7322 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u15 Z517 15),Z4759,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u31 31),(R (R (R Z6544 u40 40) u98 98) u104 104),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2652,(R Z7694 u98 98),Z2652,Z2652⟩,Z3525⟩,⟨⟨(R u15 Z728 15),(R (R Z5085 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,(R (R Z6847 u98 98) u122 122),Z1797,Z1797⟩,(R u63 Z2824 63),Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5421,Z1141,Z1141⟩,⟨(R u108 Z2276 108),(R (R Z7144 u74 74) u122 122),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z314 15),Z4452,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R Z6102 u74 74) u82 82),(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2518 49),(R Z7386 u105 105),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨Z573,Z4912,Z573,Z573⟩,⟨Z1499,(R (R (R Z6652 u40 40) u104 104) u122 122),Z1499,Z1499⟩,⟨(R u84 Z2692 84),(R (R Z7740 u98 98) u122 122),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3615⟩,⟨⟨(R u79 Z757 79),Z5163,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6891 u74 74) u98 98),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R Z2880 u40 40),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3894,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5338 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1922,(R (R (R Z6994 u40 40) u98 98) u104 104),Z1922,Z1922⟩,(R u49 Z2932 49)⟩,⟨⟨(R u84 Z186 84),(R (R Z4264 u22 22) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5623,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u110 Z2329 110),(R Z7225 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3218⟩,⟨⟨(R u88 Z382 88),Z4612,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,(R Z6226 u82 82),Z1389,Z1389⟩,⟨(R u49 Z2544 49),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3418⟩,⟨⟨(R u15 Z634 15),Z4975,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6755 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2761,(R (R Z7801 u40 40) u104 104),Z2761,Z2761⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4000,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5373 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1999 u40 40),(R (R Z7051 u74 74) u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z4304 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,Z5853,Z1283,Z1283⟩,⟨(R u110 Z2389 110),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u110 Z2389 110),(R u110 Z2389 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4708,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R u84 Z1428 84),(R Z6454 u98 98),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2610 49),(R Z7649 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩,⟨⟨Z688,Z5052,Z688,Z688⟩,⟨(R Z1733 u42 42),(R Z6829 u98 98),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R Z2801 u86 86),Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z5404 u22 22) u86 86),Z1038,Z1038⟩,⟨(R Z2214 u44 44),(R (R Z7118 u74 74) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3105 108)⟩,⟨⟨Z286,Z4388,Z286,Z286⟩,⟨Z1301,Z5994,Z1301,Z1301⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7343 u98 98),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z4787 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,Z6590,Z1480,Z1480⟩,⟨(R Z2669 u20 20),Z7703,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3553⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5102,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1810,(R Z6855 u122 122),Z1810,Z1810⟩,(R u127 Z2837 127),Z3794⟩⟩,⟨⟨⟨Z150,Z4152,Z150,Z150⟩,⟨(R (R Z1151 u24 24) u31 31),Z5511,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z320 15),Z4476,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1343,Z1343⟩,⟨(R u113 Z2527 113),(R (R Z7427 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨(R Z588 u44 44),(R (R Z4938 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1504 32),(R Z6710 u122 122),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2701 49),(R (R (R Z7751 u40 40) u98 98) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3619⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5192,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6905 u82 82),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R (R Z2885 u24 24) u40 40),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3922,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5344 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,(R (R Z7009 u40 40) u104 104),Z1931,Z1931⟩,Z2976⟩,⟨⟨(R u1 Z199 1),(R (R Z4276 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1242,Z5649,Z1242,Z1242⟩,⟨(R Z2347 u105 105),(R (R Z7232 u82 82) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u88 Z393 88),Z4632,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1394,(R (R Z6322 u40 40) u104 104),Z1394,Z1394⟩,⟨(R u49 Z2548 49),(R (R Z7598 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3437⟩,⟨⟨(R u79 Z648 79),Z4982,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z6763 u82 82) u122 122),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2776 u22 22),(R (R Z7830 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R Z5378 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,(R Z7066 u74 74),Z2016,Z2016⟩,(R u127 Z3050 127)⟩,⟨⟨Z244,(R (R Z4312 u22 22) u86 86),Z244,Z244⟩,⟨Z1288,Z5870,Z1288,Z1288⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,(R u127 Z3263 127)⟩,⟨⟨Z480,Z4724,Z480,Z480⟩,⟨(R u84 Z1435 84),Z6482,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2624 113),(R (R (R Z7667 u40 40) u104 104) u105 105),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3498⟩,⟨⟨Z705,(R (R Z5074 u22 22) u86 86),Z705,Z705⟩,⟨Z1765,Z6837,Z1765,Z1765⟩,(R Z2805 u86 86),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R (R Z5408 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2235,(R (R Z7129 u74 74) u98 98),Z2235,Z2235⟩,(R Z3119 u122 122)⟩,⟨⟨Z295,Z4408,Z295,Z295⟩,⟨Z1305,Z6018,Z1305,Z1305⟩,⟨(R u110 (R u108 Z2492 108) 110),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z4796 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R Z6626 u122 122),Z1490,Z1490⟩,⟨(R Z2673 u20 20),(R (R (R Z7717 u40 40) u104 104) u122 122),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3578⟩,⟨⟨(R u79 Z745 79),Z5118,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,(R (R Z6867 u40 40) u104 104),Z1814,Z1814⟩,(R u127 Z2847 127),Z3813⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4172,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1158 88),Z5531,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7177 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3175⟩,⟨⟨(R u79 Z340 79),Z4504,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,(R Z6174 u82 82),Z1356,Z1356⟩,⟨(R u113 Z2531 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3373⟩,⟨⟨(R u108 Z609 108),(R (R Z4943 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u32 Z1516 32),(R (R Z6724 u40 40) u104 104),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2719 49),(R Z7766 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩,⟨⟨(R u15 Z765 15),(R (R Z5319 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1879,Z6921,Z1879,Z1879⟩,(R u88 Z2898 88),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5351 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z7021 u40 40) u104 104) u122 122),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R Z2988 u42 42)⟩,⟨⟨(R u1 Z207 1),(R (R Z4284 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1262,Z5707,Z1262,Z1262⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z408 1),Z4648,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z6410 u98 98),Z1404,Z1404⟩,⟨(R u113 Z2568 113),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3460⟩,⟨⟨(R u79 Z659 79),Z4989,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6778 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2781,Z3703⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4044,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5382 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2028 u104 104),(R (R Z7081 u74 74) u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z268 u22 22),Z4336,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1292,(R Z5887 u82 82),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7291 u82 82) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z484 u42 42),Z4737,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1452,(R Z6530 u122 122),Z1452,Z1452⟩,⟨(R u113 Z2635 113),(R Z7686 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3506⟩,⟨⟨(R u110 Z712 110),(R (R Z5079 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1782,(R (R (R Z6841 u40 40) u98 98) u104 104),Z1782,Z1782⟩,(R u63 Z2814 63),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4125 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R Z5415 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z299 u86 86),Z4432,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1315,(R (R Z6074 u40 40) u104 104),Z1315,Z1315⟩,⟨(R u49 Z2510 49),(R (R Z7370 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨(R u79 Z556 79),Z4817,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,(R (R Z6642 u40 40) u104 104),Z1494,Z1494⟩,⟨(R u84 Z2686 84),(R Z7733 u98 98),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3595⟩,⟨⟨(R u79 Z750 79),Z5155,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R Z6882 u122 122),Z1821,Z1821⟩,Z2855,Z3826⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4188,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1165 88),Z5555,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2288 108),(R Z7194 u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3190⟩,⟨⟨(R u79 Z346 79),Z4568,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R (R Z6194 u82 82) u98 98),Z1370,Z1370⟩,⟨(R u113 Z2535 113),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨Z618,(R (R Z4950 u22 22) u86 86),Z618,Z618⟩,⟨Z1536,(R (R Z6738 u74 74) u98 98),Z1536,Z1536⟩,⟨(R u113 Z2733 113),(R Z7775 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩,⟨⟨(R u79 Z785 79),(R (R Z5328 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1894,Z6971,Z1894,Z1894⟩,Z2912,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z5335 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1918,(R Z6982 u98 98),Z1918,Z1918⟩,(R u49 Z2927 49)⟩,⟨⟨(R u84 Z181 84),(R (R Z4259 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5593,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2316 u46 46),(R Z7218 u82 82),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3212⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4592,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1383,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1383,Z1383⟩,⟨Z2541,Z7586,Z2541,Z2541⟩,Z3412⟩,⟨⟨(R u15 Z631 15),Z4969,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6751 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2745 113),Z7794,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3988 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R (R Z5360 u22 22) u86 86),Z934,Z934⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z7044 u74 74) u82 82),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z226 65),(R (R Z4299 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,Z5784,Z1273,Z1273⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z7254 u82 82) u98 98),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1422 84),Z6442,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2598 49),(R Z7642 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩,⟨⟨Z677,Z5034,Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6817 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2793,Z3724⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4084,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5389 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2108 u42 42),(R Z7105 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3086⟩,⟨⟨Z277,Z4360,Z277,Z277⟩,⟨Z1297,(R Z5962 u82 82),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7325 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z518 15),Z4764,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u31 31),(R Z6558 u98 98),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2655,(R (R Z7696 u98 98) u122 122),Z2655,Z2655⟩,Z3536⟩,⟨⟨(R u15 Z731 15),(R (R Z5086 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R (R Z6849 u40 40) u104 104),Z1798,Z1798⟩,(R u63 Z2826 63),Z3773⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,⟨Z1142,Z5427,Z1142,Z1142⟩,⟨(R u108 Z2277 108),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z315 15),Z4456,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R Z6118 u74 74),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u49 Z2524 49),Z7412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨Z579,Z4917,Z579,Z579⟩,⟨Z1500,(R Z6662 u105 105),Z1500,Z1500⟩,⟨(R u84 Z2693 84),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3616⟩,⟨⟨Z758,Z5164,Z758,Z758⟩,⟨(R u108 Z1852 108),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2882 u24 24) u40 40),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5339 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R (R Z6995 u98 98) u105 105),Z1923,Z1923⟩,(R u113 Z2953 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z4266 u22 22) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,Z5630,Z1235,Z1235⟩,⟨(R u110 Z2330 110),(R (R Z7226 u82 82) u122 122),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u110 Z3219 110)⟩,⟨⟨(R u88 Z385 88),Z4616,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,(R (R Z6230 u82 82) u122 122),Z1390,Z1390⟩,⟨(R u49 Z2545 49),(R (R Z7591 u98 98) u105 105),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3420⟩,⟨⟨(R u79 Z645 79),Z4976,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2765,(R (R (R Z7802 u40 40) u104 104) u122 122),Z2765,Z2765⟩,Z3680⟩⟩,⟨⟨⟨Z35,Z4004,Z35,Z35⟩,⟨(R Z941 u20 20),(R (R Z5374 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),(R (R (R Z7052 u74 74) u82 82) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z4306 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1285,Z5859,Z1285,Z1285⟩,⟨(R u110 Z2390 110),(R (R Z7264 u82 82) u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u127 Z3259 127)⟩,⟨⟨Z460,Z4712,Z460,Z460⟩,⟨(R u84 Z1429 84),Z6458,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2621 113),(R (R Z7653 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨(R Z693 u46 46),Z5053,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,(R Z2802 u86 86),Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1044 u22 22),(R (R Z5405 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2223 108),(R (R (R Z7121 u40 40) u74 74) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z288,Z4392,Z288,Z288⟩,⟨Z1302,Z5998,Z1302,Z1302⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z7346 u40 40) u104 104),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z4789 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1481,Z6594,Z1481,Z1481⟩,⟨(R Z2670 u20 20),(R (R Z7705 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3559⟩,⟨⟨(R u79 Z742 79),Z5105,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,(R (R Z6856 u40 40) u104 104),Z1811,Z1811⟩,(R u127 Z2840 127),Z3799⟩⟩,⟨⟨⟨Z152,Z4156,Z152,Z152⟩,⟨(R (R Z1153 u24 24) u31 31),Z5519,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z328 79),Z4484,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1349,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1349,Z1349⟩,⟨(R u113 Z2528 113),(R (R Z7437 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3357⟩,⟨⟨(R Z590 u44 44),(R (R Z4939 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,(R Z6713 u74 74),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R (R (R Z7752 u40 40) u98 98) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u15 Z762 15),(R (R Z5313 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z6906 u82 82),Z1871,Z1871⟩,Z2886,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5348 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R (R (R Z7016 u40 40) u104 104) u105 105),Z1934,Z1934⟩,Z2978⟩,⟨⟨(R u1 Z200 1),(R (R Z4278 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1257,Z5650,Z1257,Z1257⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z7235 u82 82),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u88 Z396 88),Z4636,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u32 Z1395 32),(R Z6346 u122 122),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2549 49),(R Z7604 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3439⟩,⟨⟨(R u79 Z656 79),Z4983,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z6769 u98 98),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R Z2777 u22 22),(R (R (R Z7831 u40 40) u104 104) u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R Z5379 u22 22) u86 86),Z960,Z960⟩,⟨(R Z2024 u104 104),(R Z7069 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3051 127)⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨Z1289,Z5871,Z1289,Z1289⟩,⟨(R u110 Z2394 110),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u110 Z2394 110),(R u110 Z2394 110)⟩,Z3264⟩,⟨⟨(R Z481 u42 42),Z4728,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1440 84),Z6486,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2632 113),(R (R Z7670 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩,⟨⟨(R u110 Z706 110),(R (R Z5075 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1770,(R Z6838 u122 122),Z1770,Z1770⟩,Z2806,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z5412 u22 22) u86 86),Z1063,Z1063⟩,⟨(R Z2241 u105 105),(R (R (R (R Z7130 u40 40) u74 74) u98 98) u104 104),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3124⟩,⟨⟨(R Z296 u86 86),Z4412,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1306,Z6022,Z1306,Z1306⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z7359 u98 98),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R Z4797 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R (R Z6630 u40 40) u104 104) u105 105),Z1491,Z1491⟩,⟨Z2678,Z7730,Z2678,Z2678⟩,Z3589⟩,⟨⟨(R u79 Z747 79),Z5128,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R (R (R Z6868 u40 40) u104 104) u122 122),Z1815,Z1815⟩,(R u127 Z2849 127),Z3817⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4176,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),Z5542,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2285 108),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3177⟩,⟨⟨(R u79 Z341 79),Z4508,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1364 u31 31),(R Z6182 u82 82),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2532 113),(R (R Z7461 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩,⟨⟨(R u108 Z610 108),(R (R Z4944 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1525 u22 22),Z6728,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2727 113),(R (R Z7767 u98 98) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3637⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5323 u22 22) u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1885,(R (R Z6925 u40 40) u104 104),Z1885,Z1885⟩,(R u88 Z2900 88),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5353 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u110 Z1958 110),(R (R Z7037 u74 74) u82 82),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R Z2989 u42 42)⟩,⟨⟨(R u1 Z211 1),(R (R Z4290 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1264,Z5755,Z1264,Z1264⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z7245 u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u1 Z411 1),Z4676,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1406 32),Z6414,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z7631 u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,Z3462⟩,⟨⟨(R u79 Z660 79),Z5001,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6783 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2782,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4058 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5384 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,(R (R Z7097 u74 74) u98 98),Z2029,Z2029⟩,(R u127 Z3062 127)⟩,⟨⟨Z269,Z4340,Z269,Z269⟩,⟨Z1293,Z5943,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7292 u82 82) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z485 u42 42),Z4747,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1453,(R Z6534 u98 98),Z1453,Z1453⟩,⟨(R u113 Z2636 113),(R Z7687 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3517⟩,⟨⟨(R u110 Z713 110),(R (R Z5080 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1788,(R (R Z6842 u98 98) u105 105),Z1788,Z1788⟩,(R u63 Z2815 63),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4126 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z5416 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7137 u74 74),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3136 63)⟩,⟨⟨Z300,Z4436,Z300,Z300⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z6078 u105 105),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u49 Z2511 49),(R (R Z7380 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u79 Z557 79),(R (R Z4905 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R (R Z6646 u40 40) u104 104),Z1495,Z1495⟩,⟨(R u84 Z2688 84),(R (R (R Z7734 u40 40) u98 98) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3601⟩,⟨⟨(R u79 Z751 79),Z5159,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,(R (R Z6884 u74 74) u82 82),Z1822,Z1822⟩,Z2859,Z3828⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4254 u22 22) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1168,Z5556,Z1168,Z1168⟩,⟨(R u108 Z2293 108),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3195⟩,⟨⟨Z349,Z4572,Z349,Z349⟩,⟨Z1371,(R Z6198 u82 82),Z1371,Z1371⟩,⟨(R u113 Z2536 113),Z7567,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3394⟩,⟨⟨(R u15 Z620 15),(R (R Z4951 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1545,(R (R (R Z6741 u40 40) u74 74) u104 104),Z1545,Z1545⟩,⟨(R u113 Z2738 113),(R (R (R Z7776 u40 40) u104 104) u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R u79 Z786 79),(R (R Z5330 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,(R Z6972 u98 98),Z1896,Z1896⟩,(R u49 Z2914 49),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26598 ok26598)
