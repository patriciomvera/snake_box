import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s34106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 93462246801444) (lf 57349)) (node (lf 8117414155484147122316) (lf 123154966773776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 12885491776) (lf 1613893) (lf 1613893)) (node (lf 131956832239784) (lf 111057050353712) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 40134926082057) (lf 1335363) (lf 103358120001584) (lf 40134926082057)) (node (lf 100617059377319) (lf 963883575726948376) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 990899676537126980) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 1134999476013858856) (lf 115456506216504) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 8855446047466539712540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 1004410478438940684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8657838145) (lf 666607519426314248) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 7600923345159537033262) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 108864469516324) (lf 794719) (lf 794719)) (node (lf 3309867) (lf 666609718449569804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3244381) (lf 111055640920100) (lf 1204363)) (node (lf 1564833) (lf 819747494782369816) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 8265096213702441074752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930667) (lf 882810542271004722) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 981891930814890000) (lf 945863679390810160) (lf 9597722763)) (node (lf 22542605918217) (lf 756690504137375772) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595473) (lf 74773166325768) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255135803) (lf 1004423676470984774) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 1135014320159031342) (lf 945864781184254022) (lf 720655664502898824)) (node (lf 32439284424723) (lf 9297978760649094119464) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961242) (lf 105012756643852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 8117315064743311228936) (lf 3195149) (lf 3195149))) (node (node (lf 1946378259) (lf 1080983768276009050) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206689) (lf 129749620613156) (lf 15101206689) (lf 15101206689)) (node (lf 3506487) (lf 76973599031308) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 990907372917112868) (lf 4630814725)) (node (lf 2214797329) (lf 1135002771930857496) (lf 2214797329) (lf 2214797329)) (node (lf 12101424440460528091144) (lf 1080987063388209224) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7584210991) (lf 107764957872184) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094170578948) (lf 113262784528408) (lf 115456506216496) (lf 1206980094170578948)) (node (lf 11745452171) (lf 8855256896282189807644) (lf 11745452171) (lf 11745452171)) (node (lf 133605361361107) (lf 891787499385962504) (lf 133605361361107) (lf 133605361361107)) (node (lf 114852675792889672658288700) (lf 1004418179583852624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 12617924756) (lf 954855485617012776) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956382669815962) (lf 891817739512496148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375385) (lf 7453286321284087955464) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 2072765) (lf 1135007169977581622) (lf 2072765) (lf 2072765)) (node (lf 1892547) (lf 990883183862710310) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 882786895388868628) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 882798990016774186) (lf 10134560903)) (node (lf 417827) (lf 954868679756480536) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242032) (lf 882808887433527356) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301723143) (lf 878297596123529256) (lf 891820483057057848) (lf 5301723143)) (node (lf 15839232140) (lf 113260167282716) (lf 15839232140) (lf 15839232140)) (node (lf 64327135158341) (lf 666609717040283660) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007711) (lf 120959097798748) (lf 1007711) (lf 1007711))) (node (node (lf 10182981046450943836164) (lf 116561319460936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104465887019158) (lf 9298167911833444024360) (lf 104465887019158) (lf 104465887019158)) (node (lf 123709890978005) (lf 122605479559188) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178789) (lf 7748515291257270468616) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230805) (lf 100065222246416) (lf 121506572230805) (lf 121506572230805)) (node (lf 96716463925156082222497824) (lf 105565599039546) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876165) (lf 1004423674591936554) (lf 1876165) (lf 1876165)) (node (lf 3539273) (lf 8117450179329202356244) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 155655) (lf 3293523) (lf 107756703318052) (lf 155655)) (node (lf 270351) (lf 756690501989793816) (lf 270351) (lf 270351)) (node (lf 11953868501719538221060) (lf 1080969471201968192) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742763) (lf 115455096930352) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454791) (lf 878297594512916496) (lf 114354578456624) (lf 92918464454791)) (node (lf 127005875314855) (lf 1080980466318344216) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 105012488036360) (lf 62128917192783) (lf 62128917192783)) (node (lf 1675407238955417700) (lf 1062972120760156228) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 82209907356971112272592904) (lf 878304193596047406) (lf 882808888842813500) (lf 82209907356971112272592904)) (node (lf 35737416622097) (lf 7084333443002902364200) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248573974) (lf 909804096918732812) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 801715503818375176) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 16912769148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 8855301942174068244526) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 111057050353700) (lf 1843423) (lf 1843423)) (node (lf 3506479) (lf 765688906225369100) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3318163) (lf 129749620293668) (lf 1597587)) (node (lf 1564827) (lf 11274616856) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 9298167925027583557696) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868458) (lf 936853737799548978) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 936857579513495600) (lf 11476787339)) (node (lf 31339370061861) (lf 8855193845887406506012) (lf 31339370061861) (lf 31339370061861)) (node (lf 131955422773392) (lf 105012487651336) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980598971) (lf 108859436556358) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155233928) (lf 13087719478) (lf 8707854109065387671632) (lf 936836693155233928)) (node (lf 12282388627) (lf 8043618178033072422952) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439131) (lf 81370236092436) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326221) (lf 765686711228645384) (lf 3326221) (lf 3326221))) (node (node (lf 3959644171) (lf 1135030262339436640) (lf 3959644171) (lf 3959644171)) (node (lf 1548475) (lf 7822257256844736544822) (lf 1548475) (lf 1548475)) (node (lf 942181) (lf 105014500917286) (lf 942181) (lf 942181)) (node (lf 3391803) (lf 8117504218126684389388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 91263223595046) (lf 10000375941)) (node (lf 6509830161) (lf 954863182198259736) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 117661569302606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 122608834625592) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 131952334995480) (lf 97864319959090) (lf 10537246859)) (node (lf 15771984011) (lf 864776895194464284) (lf 15771984011) (lf 15771984011)) (node (lf 120410953375891) (lf 936823495659749384) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067049149) (lf 114362028032080) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161436819) (lf 1080971125435793466) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 113260972589096) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522841) (lf 891787497708126216) (lf 3522841) (lf 3522841))) (node (node (lf 33537051025421) (lf 7084306408210998558736) (lf 33537051025421) (lf 33537051025421)) (node (lf 532543) (lf 123157516910646) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 105014501474342) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 1062930883168043028) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 882798990016839722) (lf 13355835527)) (node (lf 1315073083908046852) (lf 589848) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300615) (lf 138553498501216) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 891820484734795844) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 11745239183) (lf 864783498371137576) (lf 990899676335603768) (lf 11745239183)) (node (lf 26941189316623) (lf 123155772080156) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 122604942032908) (lf 51132995510293) (lf 51132995510293)) (node (lf 115457138689183988937637950) (lf 630578717843881992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14295408787) (lf 123158389325896) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 819750794525327406) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 105014769303588) (lf 121510733455517) (lf 121510733455517)) (node (lf 3309861) (lf 7674737322161552801800) (lf 3309861) (lf 3309861))) (node (node (lf 88521223348365) (lf 8855274904083629555728) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953567420) (lf 12482838586) (lf 12953567420) (lf 12953567420)) (node (lf 1892551) (lf 122606955954218) (lf 1892551) (lf 1892551)) (node (lf 3260747) (lf 909808496374530068) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 115454224236580) (lf 1138821)) (node (lf 778267) (lf 85766739034136) (lf 778267) (lf 778267)) (node (lf 125358554259650) (lf 117660629778496) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906726091) (lf 122610311200816) (lf 15906726091) (lf 15906726091))) (node (node (lf 756683911430455428) (lf 878304191582781456) (lf 7785087024) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 1135026961187029016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750363153) (lf 12818743391) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896983) (lf 909835982755938374) (lf 7986896983) (lf 7986896983))) (node (node (lf 82209907429036952849055752) (lf 11678277678) (lf 8117459212916736180292) (lf 82209907429036952849055752)) (node (lf 62126769446953) (lf 9297942731852075089960) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917328870719638) (lf 945860934504169484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293443) (lf 891787497707962376) (lf 3293443) (lf 3293443))) (node (node (lf 31338296188937) (lf 1080977173353726030) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150620029098) (lf 113261375242286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 122609505796132) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 936825693676109836) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 891820483057057828) (lf 1409359877)) (node (lf 1826967) (lf 1080956277062172696) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 14362001480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484331) (lf 990896933328093234) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 107213658325016) (lf 936859778536783920) (lf 13624500363)) (node (lf 10920724719606218145800) (lf 95667980976156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1728595) (lf 105012487716872) (lf 1728595) (lf 1728595)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 1080963977066709046) (lf 1812111379) (lf 1812111379)) (node (lf 16308920467) (lf 864783492264230952) (lf 16308920467) (lf 16308920467)) (node (lf 138003407855819) (lf 105013292957716) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 882780298319101960) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 756683904919994384) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 7822284278442500816950) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277117) (lf 882786895388770324) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3457393) (lf 801732000922091558) (lf 1105927)) (node (lf 15100813469) (lf 864793387331960856) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 119860995244116) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 122609640030264) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 909824989048946738) (lf 10537246853)) (node (lf 15906349227) (lf 8265006121918684200988) (lf 15906349227) (lf 15906349227)) (node (lf 8043744303020015894674) (lf 990896930509520904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104999932092) (lf 1004423677276291154) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424633159703) (lf 123156577386536) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057749) (lf 945837291984273428) (lf 68725987057749) (lf 68725987057749)) (node (lf 3473693) (lf 990866690986672136) (lf 3473693) (lf 3473693))) (node (node (lf 51129237020685) (lf 8264898028930557345808) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 8265069186607118663734) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 93464864096298) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 882786895388934164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7748524317148222898218) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 138546787188760) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858267791) (lf 9298239990318203011150) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177937) (lf 1004413780731969604) (lf 16175177937) (lf 16175177937))) (node (node (lf 11745222791) (lf 11274838056) (lf 936857579513495608) (lf 11745222791)) (node (lf 96218744414351) (lf 8265069172313467502620) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916741) (lf 105012756086796) (lf 14295916741) (lf 14295916741)) (node (lf 1958111) (lf 666607514862911496) (lf 1958111) (lf 1958111))) (node (node (lf 14295408773) (lf 13825761358) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 8855256906177794457646) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 105015306240036) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227943) (lf 8117504215927661133832) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 9298023783451228373008) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 117660227125306) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 105015977410608) (lf 15503777959) (lf 15503777959)) (node (lf 3440975) (lf 990873289667346452) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 97864319909924) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 1008892084880637976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7785406512) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 10939924496) (lf 103361878130736) (lf 1138699)) (node (lf 8486322024707295297670) (lf 6420223628153316507676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502259728) (lf 666607518017028104) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520417976457) (lf 954870335063883822) (lf 945863681672626244) (lf 88520417976457)) (node (lf 11216124835161333678120) (lf 7600878305864728363048) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1843413) (lf 990868890211549196) (lf 1843413) (lf 1843413)) (node (lf 3457287) (lf 1062924286098178056) (lf 3457287) (lf 3457287))) (node (node (lf 10330428896601853558792) (lf 1008923977362178134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 120959097602084) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309875) (lf 882782497342423052) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 1062957271447273508) (lf 2483134469)) (node (lf 2214830105) (lf 95662343831576) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 16912449608) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 97864320278578) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559941) (lf 13086818328) (lf 1062963868517138480) (lf 15944059559941)) (node (lf 32438747488267) (lf 7084369465202851627036) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 882810539452432392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329366109) (lf 1062972121162809418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (node (lf 12617924756) (lf 8265006128515753967656) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029675210) (lf 122605479067668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 945830694041813000) (lf 3227925) (lf 3227925))) (node (node (lf 12550627467) (lf 1134986279256260624) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 12214403126) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 936839988334166054) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 747678909788897300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 936839987327336486) (lf 2617434119)) (node (lf 1008911880453062800) (lf 1080966172666970136) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982089117834) (lf 119861129461846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 12818743352) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 981891931620196380) (lf 945853786067976242) (lf 1140973575)) (node (lf 15839232170) (lf 954848888547246108) (lf 15839232170) (lf 15839232170)) (node (lf 1744981) (lf 1062924286098661384) (lf 1744981) (lf 1744981)) (node (lf 1056879) (lf 115456506323026) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074117) (lf 1080971125838446656) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730988573316399126) (lf 8855364989270316662824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492374438441861204) (lf 1062930883168428052) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3440927) (lf 7305757404690416893960) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 7084333429808762830864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 9298113876334496874550) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 882798991828877354) (lf 7852564549) (lf 7852564549)) (node (lf 3375433) (lf 81371645542420) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40133852209157) (lf 3473791) (lf 882803388063301680) (lf 40133852209157)) (node (lf 88858040197222780681601030) (lf 14630469656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8191291231262545068174) (lf 8855446078252865290324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 945863686705791044) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 963877533915988008) (lf 936859778536783928) (lf 9346855575561)) (node (lf 855780147877691534) (lf 8855392004271011168284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804037) (lf 76972189745164) (lf 14832804037) (lf 14832804037)) (node (lf 8658067553) (lf 7674512142180183867400) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 14362632278) (lf 5838675991) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 7822257252446690033710) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232520860) (lf 105015977410596) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162411) (lf 1062924286635638792) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 113259361976336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 138550948364346) (lf 1614019) (lf 1614019)) (node (lf 1974501) (lf 122608700391472) (lf 1974501) (lf 1974501)) (node (lf 3178833) (lf 882796790993436708) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 936842186350477348) (lf 90117)) (node (lf 8117414157133615890572) (lf 131951059927056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 927847081589669952) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 114362027737136) (lf 1925227) (lf 1925227))) (node (node (lf 79790579942186610048679940) (lf 107212047581200) (lf 107756703383600) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 1080977167783411736) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412361) (lf 8855446081551400173658) (lf 53331750412361) (lf 53331750412361)) (node (lf 137455262646450) (lf 1004423676336767044) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 44531361882121) (lf 1135014319756378152) (lf 120954064437304) (lf 44531361882121)) (node (lf 35737416622121) (lf 9298167905236374257692) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 891817738975625228) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 747672307484622856) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 7822284274044454305838) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 108858027065380) (lf 778331) (lf 778331)) (node (lf 3326251) (lf 76969035464716) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3277149) (lf 114354578456612) (lf 1335435)) (node (lf 1826977) (lf 837761893560287256) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 8855392024062220468288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930661) (lf 1004410480989077554) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 1008895936393117712) (lf 990899676335603760) (lf 10403029131)) (node (lf 31339370061863) (lf 92369446043676) (lf 31339370061863) (lf 31339370061863)) (node (lf 132506252353681) (lf 122604673597448) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980599027) (lf 1062958370959122502) (lf 16980599027) (lf 16980599027))) (node (node (lf 7674566190327676371080) (lf 878304194132918326) (lf 990900777458040902) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 7084387486198430908456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 76973599350796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 747672312719130632) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 1080983770423492698) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656265465884) (lf 9298239972726016966702) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1013431976714698912) (lf 12818743332) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211577) (lf 7748515293456293724172) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 115456506216484) (lf 9463472261)) (node (lf 4362346521) (lf 837769590141796376) (lf 4362346521) (lf 4362346521)) (node (lf 1477224663142154248) (lf 1135030259721961544) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449731119) (lf 107758515421240) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094371930116) (lf 116553870237720) (lf 1062970465587003440) (lf 1206980094371930116)) (node (lf 15772016811) (lf 837755297430192156) (lf 15772016811) (lf 15772016811)) (node (lf 120410819158163) (lf 1004411577682149384) (lf 120410819158163) (lf 120410819158163)) (node (lf 114852675792889672121417788) (lf 990906280049344592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 1008908582051905594) (lf 14161207443) (lf 14161207443)) (node (lf 1540244) (lf 1008898681950765096) (lf 1540244) (lf 1540244)) (node (lf 1810525) (lf 891794096455729172) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 801715508247674888) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 8855139796094808195088) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 113261912113206) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1004423674323501094) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 936830091722620948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 936842186350526506) (lf 11208302727)) (node (lf 1368227) (lf 1008911876090232856) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 131956025983066) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 1004410481660166204) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301985295) (lf 819747502097350696) (lf 909834881834975288) (lf 5301985295)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1004384090159480844) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 122610311397468) (lf 974959) (lf 974959))) (node (node (lf 10182981046451145187332) (lf 117660831105096) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 104465886920854) (lf 9298239969427482083368) (lf 104465886920854) (lf 104465886920854)) (node (lf 139103322218715) (lf 105014500835364) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195173) (lf 8117450172732132589576) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 7822239221555506102288) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 8043645209526441345082) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 1062942977796333610) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 8707745989688981749780) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 108856349163556) (lf 155659)) (node (lf 778273) (lf 783712100156669976) (lf 778273) (lf 778273)) (node (lf 11953940559313576148996) (lf 1135012667535720512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 122609640030256) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454789) (lf 819744752043212816) (lf 115454224302128) (lf 92918464454789)) (node (lf 100617059360903) (lf 1135023662652096536) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 107764958093380) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675403390463279188) (lf 107764958265412) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 82209907429028706310520840) (lf 878307492130979886) (lf 936852084371357756) (lf 82209907429028706310520840)) (node (lf 62126769446959) (lf 783718698971414568) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134471) (lf 1004413776973873164) (lf 14430134471) (lf 14430134471)) (node (lf 3227907) (lf 74770549080072) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301653) (lf 1008919577168183374) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260109995) (lf 9298023799943902789678) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 122609103093796) (lf 1827035) (lf 1827035)) (node (lf 3211569) (lf 76969572433932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7785087012) (lf 7158066364012550996100)) (node (lf 1826971) (lf 927833887449874456) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 9298239982621621616704) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 936846585403932722) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 990900775847247920) (lf 13624270987)) (node (lf 26940786647049) (lf 9297915703657241051164) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670224) (lf 74773166424072) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315739) (lf 122608835002438) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155217544) (lf 927848737836482614) (lf 990906275016179792) (lf 936836693155217544)) (node (lf 16308953267) (lf 8264979106917989695528) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139083) (lf 122605478903828) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375377) (lf 801715503818473480) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 1135030264486920288) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 8855274924974350483510) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 860285396503117862) (lf 876647) (lf 876647)) (node (lf 3440955) (lf 945832895347048460) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 882796790993518630) (lf 13221601413)) (node (lf 6510092321) (lf 1008906378532012056) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 123159127523406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 111063492804664) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 131954482479128) (lf 846774594265645106) (lf 86321394720901)) (node (lf 102816082649227) (lf 105563585773596) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 945860934235734024) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104127525053) (lf 122609506091088) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7748434236364146507923) (lf 105564055601216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 116559507521576) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605909) (lf 936830092729516052) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375389) (lf 909801896486043656) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 756683907067609104) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 131953610063926) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 91267250511910) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 81371645476884) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 936842186350592042) (lf 11208417415)) (node (lf 1315106069458231330) (lf 116553870278680) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967755) (lf 138554572243056) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194349) (lf 1004411581708681284) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892722831) (lf 107213658587176) (lf 1062957271447273528) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 131951865233436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 860278797688422412) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 630578718380752904) (lf 2056431) (lf 2056431))) (node (node (lf 10537312389) (lf 131952334995528) (lf 10537312389) (lf 10537312389)) (node (lf 35737953443865) (lf 100067235512366) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 122606955348004) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326245) (lf 8117459179931387346952) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682645) (lf 864770298124697616) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624304800) (lf 1008908577555415098) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892519) (lf 105015306240048) (lf 1892519) (lf 1892519)) (node (lf 3293515) (lf 936830094138802196) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 120952453464100) (lf 1204357)) (node (lf 188431) (lf 10469212184) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 119859653066816) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726059) (lf 129755190755376) (lf 15906726059) (lf 15906726059))) (node (node (lf 92368171745412) (lf 864780748316999696) (lf 882808885621522480) (lf 92368171745412)) (node (lf 8486322024707362447522) (lf 1080987063388209176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843385361) (lf 860264503768612872) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896951) (lf 1004413780866187334) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724190736521) (lf 11677491246) (lf 891820486144081988) (lf 79724190736521)) (node (lf 62125695639569) (lf 6863008542915004121128) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101255893) (lf 945832893937762316) (lf 15101255893) (lf 15101255893)) (node (lf 3318163) (lf 909801896485879816) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 1135020368882270286) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 116559910174766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 115461539381284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162419) (lf 945832893065068556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 936856480001851428) (lf 2483101701)) (node (lf 1564815) (lf 1134999473395925016) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 14630469704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 1004423675128807474) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 107214061027352) (lf 111058459639856) (lf 7453250302387237781643)) (node (lf 11342766217) (lf 7600842270470639566876) (lf 11342766217) (lf 11342766217)) (node (lf 50033618231379) (lf 74773166489608) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846119099) (lf 990902975072010314) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 1080971125167358006) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 105564391079976) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 81370236190740) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522833) (lf 891787497708060680) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 783705503086870544) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 8265006136212335362102) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 891817740720455718) (lf 1892581) (lf 1892581)) (node (lf 3326269) (lf 945837291111481364) (lf 3326269) (lf 3326269)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 882796790993584166) (lf 2617319431)) (node (lf 12953329809) (lf 102259413696536) (lf 12953329809) (lf 12953329809)) (node (lf 120410416439435) (lf 123159530176596) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 120959097602104) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 878304192388087836) (lf 7748569357542543196210) (lf 702640716170477700)) (node (lf 15906201741) (lf 8855301932278463594524) (lf 15906201741) (lf 15906201741)) (node (lf 8929188018558074372242) (lf 990866691188293640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1139548160517701820) (lf 1062964968028889170) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 46731190509587) (lf 927848738507571264) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 131952670539816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555767837) (lf 1004418175557320724) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490077) (lf 1062924286098341896) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 9297915697060171284496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 8855364996966898057270) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1004400584847409194) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 936830091722686484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3539325) (lf 891806192492920874) (lf 1122313)) (node (lf 1368103) (lf 13825064984) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 8265105231896812109908) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507124990160) (lf 936856487451033668) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13892706439) (lf 13087604776) (lf 945864778902454328) (lf 13892706439)) (node (lf 131403384971431) (lf 8855364982673246896156) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 76972189679628) (lf 14295916693) (lf 14295916693)) (node (lf 1958079) (lf 7231790284410349322248) (lf 1958079) (lf 1958079))) (node (node (lf 954848892909928580) (lf 13826023502) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 9297978763947629002798) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 122607492284452) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309863) (lf 8117513223126915891208) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 9664266256) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 119859250413626) (lf 581699) (lf 581699)) (node (lf 1974503) (lf 107756703440944) (lf 1974503) (lf 1974503)) (node (lf 3457359) (lf 1062930883705405460) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 103358120001572) (lf 1204359)) (node (lf 1319067) (lf 1080949679992307736) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 7896134310629814681664) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 14966226992) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 927831143100301328) (lf 891820483057057840) (lf 2885787659)) (node (lf 1384489) (lf 6715371533333206204444) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078771728) (lf 1004384089891045384) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 114908697043081) (lf 963877534318641198) (lf 990899677946413124) (lf 114908697043081)) (node (lf 11216124826914795094032) (lf 7822239234749645635624) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15034138836) (lf 1004423672578670604) (lf 15034138836) (lf 15034138836)) (node (lf 3211529) (lf 74774575611912) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598984) (lf 1080981571400237142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 131953073193006) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 120952655151140) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326259) (lf 891789696731381772) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 107759924707364) (lf 4630618117)) (node (lf 2214830097) (lf 11677319192) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 1008922871206674504) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 122607492825138) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 1335320) (lf 114356994572336) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 819740898920677404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 882780300131205128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329366077) (lf 122609103437898) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 10403094675) (lf 10403094675)) (node (lf 1540274) (lf 8855301938875533361192) (lf 1540274) (lf 1540274)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 990866690986606600) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 927841584031531062) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 945860936248999974) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 765693304271880212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 990883183661088806) (lf 4765048839)) (node (lf 303139) (lf 1135009369000722456) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 123159664394326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946225) (lf 7785406520) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154255887) (lf 1008913529384468508) (lf 990889782341763122) (lf 3154255887)) (node (lf 15839084684) (lf 1008892084880998428) (lf 15839084684) (lf 15839084684)) (node (lf 51132995625029) (lf 105012488208392) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056863) (lf 122609640308818) (lf 1056863) (lf 1056863))) (node (node (lf 10182728842672787832836) (lf 1335368) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 7896161319033439420456) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406669852) (lf 1062972117538930708) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3473695) (lf 7453331357280361742344) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 783705504831881232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222010417) (lf 8855446061760190873654) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 1004411579963850794) (lf 7852564517) (lf 7852564517)) (node (lf 3424585) (lf 846758101591228436) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 936846584397054000) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 15033171992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 9298167936022699835476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 981891932425502760) (lf 1062963868517138488) (lf 26939175854093)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 846753702135431180) (lf 14832803989) (lf 14832803989)) (node (lf 8658067521) (lf 7748299118475156291592) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838659591) (lf 14362894422) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550665770) (lf 8855274920576303972398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763703452) (lf 107764957872164) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195179) (lf 666609714423037964) (lf 3195179) (lf 3195179))) (node (node (lf 8117288054694580748428) (lf 116557896908816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 8265096210403906191418) (lf 1630403) (lf 1630403)) (node (lf 16175112361) (lf 108864469516336) (lf 16175112361) (lf 16175112361)) (node (lf 3211601) (lf 936839987327189028) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 3758489636) (lf 155653)) (node (lf 270363) (lf 138548129792016) (lf 270363) (lf 270363)) (node (lf 46734143692805) (lf 954868679756546112) (lf 46734143692805) (lf 46734143692805)) (node (lf 8255283307) (lf 114355585286192) (lf 8255283307) (lf 8255283307))) (node (node (lf 79791760605864921497911300) (lf 734172510832263184) (lf 108856349229104) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 1135020364117164056) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434569) (lf 9298167939321234718810) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329415253) (lf 1062957277017636932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44533509398541) (lf 819750800632234030) (lf 7674728343549600366652) (lf 44533509398541)) (node (lf 26941189333009) (lf 9298239962830412316700) (lf 26941189333009) (lf 26941189333009)) (node (lf 12617996332616565440534) (lf 891789698409218060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3187075) (lf 765686706262540296) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 16107462768) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 7896071250339426730030) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 122608834625572) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 76969572335628) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3293533) (lf 115454224302116) (lf 1597579)) (node (lf 1269911) (lf 864783491727163416) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 9298113881832055013440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 1004411580500721714) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 1062957271447273520) (lf 11476770955)) (node (lf 26940786663433) (lf 7822176177757792567324) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429430990) (lf 860278797419986952) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980599019) (lf 1062972120894373958) (lf 16980599019) (lf 16980599019))) (node (node (lf 936828446616682632) (lf 107214598111286) (lf 8117504252211544850506) (lf 936828446616682632)) (node (lf 11289920815357025861650) (lf 837761894499958824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 122604942688268) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260685) (lf 765686706665242632) (lf 3260685) (lf 3260685))) (node (node (lf 6107144219) (lf 1080987066810892384) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 7084387493895012302902) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 7785406500) (lf 843877) (lf 843877)) (node (lf 3277113) (lf 8707745985290935238668) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 120954064437284) (lf 10000343173)) (node (lf 6509830169) (lf 100060390408216) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1135039055815114824) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 122608700391480) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 123156241842200) (lf 120954064437296) (lf 86321394720907)) (node (lf 12550758539) (lf 102265050841116) (lf 12550758539) (lf 12550758539)) (node (lf 133604958691475) (lf 909801897895477256) (lf 133604958691475) (lf 133604958691475)) (node (lf 139105067180253) (lf 990906273606893648) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1008913531397734458) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1080956277062434856) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 1004411578487455764) (lf 53332555817045) (lf 53332555817045)) (node (lf 3473689) (lf 846751500763332616) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025429) (lf 6715371526736136437776) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 116560447045686) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1062940778773078054) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 945837291111579668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 801734199945347114) (lf 13355786375)) (node (lf 1400995) (lf 1080969471201902616) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465414) (lf 138553095848026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991998988336) (lf 1004418178241675324) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 878301994170105896) (lf 936856480001851448) (lf 9731956875)) (node (lf 26941189349415) (lf 117658213859356) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 105012755988492) (lf 64327135158293) (lf 64327135158293)) (node (lf 974943) (lf 129755190820972) (lf 974943) (lf 974943))) (node (node (lf 10537312403) (lf 119859854393416) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558569) (lf 6863008546213539004462) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 91265840758820) (lf 123709890977949) (lf 123709890977949)) (node (lf 3227941) (lf 882780301540491272) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 7084387473004291375120) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288176160) (lf 8265006138411358617658) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 1062972119015325738) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 882786898610257940) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 111055640854564) (lf 77978150488493595035746308)) (node (lf 221207) (lf 837755296490422296) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 113262583201856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 120959097602096) (lf 16040960235) (lf 16040960235))) (node (node (lf 756683911430455428) (lf 878301992559493136) (lf 120952453529648) (lf 756683911430455428)) (node (lf 127005875364007) (lf 1080981565829988376) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 115461539487826) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 107759924928580) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849072140) (lf 107214061240366) (lf 945859283626115132) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 95668786282536) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134423) (lf 936853735249412108) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 846751500763168776) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301641) (lf 1008919579315667022) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260044443) (lf 11677532206) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 114362027737124) (lf 1827031) (lf 1827031)) (node (lf 3244337) (lf 882782497342357516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3408225) (lf 936852081955274788) (lf 1089541)) (node (lf 1237135) (lf 954855485616750616) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 13825065032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441600868452) (lf 1004417078058942514) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 1062958370958917680) (lf 11476885643)) (node (lf 31338833158153) (lf 6862972507520915324956) (lf 31338833158153) (lf 31338833158153)) (node (lf 1080987069898670224) (lf 122604673695752) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315707) (lf 936859779543466058) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 990907374527807570) (lf 1204243)) (node (lf 12550824083) (lf 8855274917277769089064) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440913) (lf 74770549178376) (lf 3440913) (lf 3440913))) (node (node (lf 10537361555) (lf 1135039058432458864) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 864791188845625398) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 882810541465698342) (lf 942183) (lf 942183)) (node (lf 3506491) (lf 81367081975828) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 936839987327270950) (lf 13221666949)) (node (lf 10805813393) (lf 1080963973643681816) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 131955220676686) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 114362027737144) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 878294296783290396) (lf 882803391284674610) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 7600923335263932383260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 945830694914506760) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105000063196) (lf 990907379560972370) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 117659019165736) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 1004417076045676564) (lf 51133398294557) (lf 51133398294557)) (node (lf 3391773) (lf 936823494652919816) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521685) (lf 92368640737296) (lf 51129505521685) (lf 51129505521685)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 122606687518758) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 7748434233061047418900) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 93466273447978) (lf 13355901063)) (node (lf 10773348921001831055364) (lf 123151745351704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300559) (lf 8265105228598277226574) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 909834889686761540) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222795) (lf 11274616867) (lf 107759924707384) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 138548935098396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1004393985764278284) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415))) (node (node (lf 117108525670533) (lf 131954482479176) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445192728) (lf 7600878309163263246382) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 139103322218709) (lf 12818186276) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162407) (lf 891787500795248648) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638221) (lf 105562780467216) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953567392) (lf 1135009369000837178) (lf 12953567392) (lf 12953567392)) (node (lf 16040911047) (lf 122607492284464) (lf 16040911047) (lf 16040911047)) (node (lf 3342667) (lf 8117513229723985657876) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 129749620228132) (lf 1335429)) (node (lf 778263) (lf 954848888546885656) (lf 778263) (lf 778263)) (node (lf 125357547602052) (lf 123158187999296) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 129749620613168) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368641532038) (lf 878307490117713936) (lf 990895278289027120) (lf 92368641532038)) (node (lf 8486285992611741450374) (lf 1135030259721961496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 630578720997998600) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 936857580520210502) (lf 7986798679) (lf 7986798679))) (node (node (lf 114908697059469) (lf 13087653934) (lf 8117504248913009967172) (lf 114908697059469)) (node (lf 62126769446929) (lf 819747495990444072) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761493) (lf 1004418175020449804) (lf 1761493) (lf 1761493)) (node (lf 3350935) (lf 936823494652755976) (lf 3350935) (lf 3350935))) (node (node (lf 10330320810210796666888) (lf 1008922871206674499) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150619963546) (lf 117659421818926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 115455096930340) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227955) (lf 76973598965772) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 945863679390810148) (lf 4630585349)) (node (lf 1826959) (lf 837765192095219736) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 15033172040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 1062972119552196658) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 107214597963800) (lf 945870276460675120) (lf 1155085)) (node (lf 11342758024) (lf 8855220867485170778140) (lf 11342758024) (lf 11342758024)) (node (lf 102158438020456222141603906) (lf 122604673761288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298289549712696230074) (lf 1004423676739420234) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 1135014320695902262) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 7600923341861002149928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 1004400583371014164) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178773) (lf 909801896485978120) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 864770297587499024) (lf 12550627475) (lf 12550627475)) (node (lf 1581245) (lf 8855301946572114755638) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 909832139229970470) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 990873288056274964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 891803990382542886) (lf 4764803079)) (node (lf 15100813457) (lf 12482723864) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 131955623329876) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 129755190755384) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 107212853280796) (lf 8117504239017405317170) (lf 1171471)) (node (lf 15906349197) (lf 10469572636) (lf 15906349197) (lf 15906349197)) (node (lf 8929206032956583854226) (lf 1004423672310235144) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104060407996) (lf 1062972121699680338) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 15944596496389) (lf 1008911880586788928) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 138549740404776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 990873288258060308) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522845) (lf 74774575775752) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 6715398548333900709904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 8265096208204882935862) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 105014769418282) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 945837291111645204) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541129293831) (lf 3359103) (lf 936842188766707754) (lf 22541129293831)) (node (lf 30239724216359) (lf 14227767320) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 8265123246295321624660) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 936856481008582724) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 927848736896958504) (lf 990900775847247928) (lf 13892968591)) (node (lf 131403384971407) (lf 8043735265026314502172) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 1004400582834143244) (lf 121510330785989) (lf 121510330785989)) (node (lf 137454927200446) (lf 7305577260705321746440) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 7084387489496965791790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 4228317220) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326247) (lf 945830696323792904) (lf 3326247) (lf 3326247))) (node (node (lf 121508719730837) (lf 954842291477479440) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 123157785346106) (lf 614467) (lf 614467)) (node (lf 16175128745) (lf 107764957872176) (lf 16175128745) (lf 16175128745)) (node (lf 3490127) (lf 91262686642212) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 107756703383588) (lf 1335431)) (node (lf 1319063) (lf 1134992876326060056) (lf 1319063) (lf 1319063)) (node (lf 56630687899719) (lf 8265069192104676802624) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772246187) (lf 860290894866645042) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 909834881834975280) (lf 5033271307)) (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353743) (lf 74771018842120) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389615707) (lf 990900782491205702) (lf 8389615707) (lf 8389615707))) (node (node (lf 114909770817677) (lf 1008913530592428078) (lf 1062957271984472132) (lf 114909770817677)) (node (lf 11216124835161333628944) (lf 8264961092519480180776) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 747672308155727880) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345582600) (lf 1135024766928781398) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 138550143057966) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305041) (lf 122610311200804) (lf 15101305041) (lf 15101305041)) (node (lf 3359031) (lf 936825693676175372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 936857579513495588) (lf 2483200005)) (node (lf 4362346525) (lf 1008901980485435416) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 1135023662652096584) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211047) (lf 105015977410616) (lf 7584211047) (lf 7584211047))) (node (node (lf 1206973497100812292) (lf 548888) (lf 990907372917112880) (lf 1206973497100812292)) (node (lf 10994736881380117200906) (lf 100066027552796) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 1004410478170505224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329235005) (lf 945870283775557712) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 12013707411) (lf 12013707411)) (node (lf 12617924756) (lf 9298023796645367906344) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 1062924286098276360) (lf 3293461) (lf 3293461))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 1008906378532159542) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 765693308298412052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79187223900077411688054791) (lf 3277173) (lf 1062940778772758566) (lf 79187223900077411688054791)) (node (lf 319523) (lf 105557948629016) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 131955757547606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722499121) (lf 14966227000) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301739535) (lf 1080953531236483100) (lf 1062947376379822130) (lf 5301739535)) (node (lf 129754989936780) (lf 1080949679992668188) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045651) (lf 74774576095240) (lf 64327672045651) (lf 64327672045651)) (node (lf 1007735) (lf 1062970471157170268) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046451145187346) (lf 1597512) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 855784546461073558) (lf 8265096200508301541416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 105181121531399715726983196) (lf 105013293514772) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3490079) (lf 8117414143935113560072) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 95667175669776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35737953509409) (lf 9298239977124063477814) (lf 35737953509409) (lf 35737953509409)) (node (lf 6778560549) (lf 1004418177033715754) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 7305793440084505690132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 990889780730806320) (lf 40133852274697)) (node (lf 88859811120682653817520134) (lf 16107044888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092566125265038) (lf 9298239993616737894484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 1004418178778546244) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 1008913530189774888) (lf 114356994572344) (lf 26939175854089)) (node (lf 1071961176664260750) (lf 8265123215508996046876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295802005) (lf 882810539720867852) (lf 14295802005) (lf 14295802005)) (node (lf 8657969249) (lf 8117233999950018412552) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 864786790799114286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 107758515421220) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939732) (lf 117657408552976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 8855446063959214129210) (lf 1663171) (lf 1663171)) (node (lf 1876137) (lf 108858027065392) (lf 1876137) (lf 1876137)) (node (lf 3244369) (lf 990883183660941348) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 103358119936036) (lf 90119)) (node (lf 270359) (lf 9298239956233342550032) (lf 270359) (lf 270359)) (node (lf 11953940565910847266882) (lf 1008911876090298432) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315742795) (lf 115461539381296) (lf 7315742795) (lf 7315742795))) (node (node (lf 79791760605869319544422404) (lf 878294295977984016) (lf 111055640920112) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 1008922871206674456) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523123217) (lf 9298240000213807661152) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101522781798484) (lf 1062957271447494724) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44533509398537) (lf 878301994572759086) (lf 7748515319844572790844) (lf 44533509398537)) (node (lf 62125695688745) (lf 6862972514117985091624) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 1004411577950584844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 74770012209160) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 16107724912) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393243) (lf 8265006131814288850990) (lf 138001394393243) (lf 138001394393243)) (node (lf 778319) (lf 111063492804644) (lf 778319) (lf 778319)) (node (lf 3440943) (lf 747674507715854348) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3342685) (lf 120952453529636) (lf 1335443)) (node (lf 1269903) (lf 92363808899096) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 8855446067257749012544) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639371844329750628) (lf 1004413779524010034) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 1080953530431176720) (lf 107759924707376) (lf 13624254603)) (node (lf 31338833174537) (lf 8264898035527627112476) (lf 31338833174537) (lf 31338833174537)) (node (lf 123159329751184) (lf 860280996443275272) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980599003) (lf 108864469893190) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155233932) (lf 12215148598) (lf 8117513262709334491216) (lf 936836693155233932)) (node (lf 12550856883) (lf 102265856147496) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139091) (lf 105013292859412) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293453) (lf 7453250292487068925960) (lf 3293453) (lf 3293453))) (node (node (lf 3959644179) (lf 1080987068958376032) (lf 3959644179) (lf 3959644179)) (node (lf 12953559227) (lf 102266795671606) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 14966226980) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 882782500563746828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 129750157590564) (lf 13221568645)) (node (lf 4362346513) (lf 12214255640) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 116562057658446) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 108864469516344) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 123158389325848) (lf 129750157590576) (lf 9731940491)) (node (lf 15772115115) (lf 8855274910680699322396) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 936853734980976648) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067180221) (lf 1062963868517261392) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1134999473396187176) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490073) (lf 882780298319167496) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069845) (lf 6862945479326081286160) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1062972118746890278) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 990873288056373268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 846770192461004842) (lf 11208351879)) (node (lf 1466531) (lf 1135012667535654936) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 131956428636256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323012656) (lf 891820491177246788) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9731956871) (lf 878304193193394216) (lf 945863679390810168) (lf 9731956871)) (node (lf 26941189349391) (lf 119857237147676) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327672045637) (lf 76972189581324) (lf 64327672045637) (lf 64327672045637)) (node (lf 909407) (lf 129757338304620) (lf 909407) (lf 909407))) (node (node (lf 117108525670547) (lf 123156241842248) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 7084369475098456277038) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 122606686879780) (lf 139103053766869) (lf 139103053766869)) (node (lf 3260709) (lf 7453376393276635529224) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730843) (lf 102264245534736) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268019740704) (lf 8855301948771138011194) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1958119) (lf 93466273767466) (lf 1958119) (lf 1958119)) (node (lf 3244363) (lf 891794097865015316) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 114354578391076) (lf 1106053)) (node (lf 221199) (lf 864776894657298456) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 116561118134336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 120952655151152) (lf 16846266603) (lf 16846266603))) (node (node (lf 79174032212100) (lf 837759150552727568) (lf 129749620293680) (lf 79174032212100)) (node (lf 127005875298439) (lf 1008926169741606936) (lf 127005875298439) (lf 127005875298439)) (node (lf 62128917192777) (lf 120959097626716) (lf 62128917192777) (lf 62128917192777)) (node (lf 1675407238955302996) (lf 122608700784708) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 82209907429036952849072136) (lf 11677319203) (lf 7748524331441874059332) (lf 82209907429036952849072136)) (node (lf 35737416572945) (lf 8264925063722461151272) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430036119) (lf 936825694683004940) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 882780298319003656) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 1080977171206242382) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 1080959575597318190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 114355585286180) (lf 1827023) (lf 1827023)) (node (lf 3309873) (lf 891789696731316236) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3440993) (lf 990895278289027108) (lf 872488965)) (node (lf 1564823) (lf 1008898681950502936) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 14227767368) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 945860937054306354) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 92369915805720) (lf 108859436351536) (lf 13624369291)) (node (lf 31339370061833) (lf 7084333436405832597532) (lf 31339370061833) (lf 31339370061833)) (node (lf 131956429430928) (lf 860285394489851912) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 1008913531129298998) (lf 1543675923) (lf 1543675923)) (node (lf 16308986035) (lf 9297996775047603634216) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139035) (lf 1004393986301149204) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457297) (lf 846751500763267080) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 105565330604086) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 882796792805621798) (lf 942187) (lf 942187)) (node (lf 3522875) (lf 81367618846740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 882786900221427845) (lf 3441009) (lf 990883183661023270) (lf 882786900221427845)) (node (lf 12953329821) (lf 1135007169977434136) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 117661971955796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 115461539381304) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 878297595318222876) (lf 891810590539431986) (lf 10537279629)) (node (lf 12684976269) (lf 7896071240443822080028) (lf 12684976269) (lf 12684976269)) (node (lf 8929206034056162730178) (lf 1004418174752014344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139105000063164) (lf 990907373118521426) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633258023) (lf 119858042454056) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 945860935041040404) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440925) (lf 945830694041878536) (lf 3440925) (lf 3440925))) (node (node (lf 33537050976269) (lf 7822176171160722800656) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 7896134305132256542774) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 105014769352746) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 801722105317441556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 7305793452179133595690) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 131948912115736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 9298167932724164952142) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194321) (lf 909834883244310596) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892706443) (lf 11275624488) (lf 909835981346619448) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 7896134290838605381660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804051) (lf 1004396184787566604) (lf 14832804051) (lf 14832804051)) (node (lf 2056383) (lf 666607514057605128) (lf 2056383) (lf 2056383))) (node (node (lf 14295474325) (lf 138551552344136) (lf 14295474325) (lf 14295474325)) (node (lf 1405158271937216536) (lf 8264961095818015064110) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 139103322218653) (lf 6375735332) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211559) (lf 909801899304763400) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682637) (lf 7822284257551779889168) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 116560715481146) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 12818251824) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 945837293393559572) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 7785021476) (lf 1597573)) (node (lf 778255) (lf 981870486713761816) (lf 778255) (lf 778255)) (node (lf 1026937276495052932) (lf 131954281152576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 12818743344) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532036) (lf 107212047974416) (lf 1062952873400696880) (lf 92368641532036)) (node (lf 8486322021408760414342) (lf 1135039055815114776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716473473078771784) (lf 860268901815189512) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986798647) (lf 945864786217418822) (lf 7986798647) (lf 7986798647))) (node (node (lf 114908697059465) (lf 927848737299611694) (lf 8117513256112264724548) (lf 114908697059465)) (node (lf 11215908654132681310224) (lf 100066832859176) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843415) (lf 990896930777956364) (lf 1843415) (lf 1843415)) (node (lf 3408135) (lf 990866690986508296) (lf 3408135) (lf 3408135))) (node (node (lf 10330428900450345598996) (lf 1080980471888609364) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 119858445107246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 122609640030244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277107) (lf 801717707270930444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 990899676335603748) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 864786790262095896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120453701) (lf 16107044936) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 105015306780722) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559947) (lf 105564055535640) (lf 990906273405468720) (lf 15944059559947)) (node (lf 1400875) (lf 9297942725255005323292) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 860290892048072712) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072701) (lf 1062960569982378058) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 107214866546746) (lf 5570453523) (lf 5570453523)) (node (lf 12685041813) (lf 7822284270745919422504) (lf 12685041813) (lf 12685041813)) (node (lf 138003407790235) (lf 105013293023252) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195157) (lf 936823494652854280) (lf 3195157) (lf 3195157))) (node (node (lf 14698111123) (lf 9663873040) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 9298023804341949300790) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 936853736994242598) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 81371645378580) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3539313) (lf 909818389160460326) (lf 2617368583)) (node (lf 15101075617) (lf 954865381221548056) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173398212802) (lf 138552693194836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 129749620613176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 10940022812) (lf 936846586813218866) (lf 1140973579)) (node (lf 12617859212) (lf 927827290380369948) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056095482002) (lf 1062954524547579912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 115461539659858) (lf 1056887) (lf 1056887))) (node (node (lf 46731190542357) (lf 1080969474624847936) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 7822347321140702724136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1004423673115541524) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359007) (lf 7231970428395444469768) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 6862972500923845558288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 8855392018564662329398) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 990873288056438804) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852209159) (lf 3383707) (lf 97860293378096) (lf 40133852209159)) (node (lf 56628003266567) (lf 14362001432) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297862) (lf 9298140914424935563348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 1004417079266902084) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 954870334661230632) (lf 108859436351544) (lf 1187857)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 105012756152332) (lf 121510330785941) (lf 121510330785941)) (node (lf 8658067569) (lf 7453151213295266594824) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 102266258800686) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 12818251812) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3424553) (lf 990866692597579784) (lf 3424553) (lf 3424553))) (node (node (lf 121508719730829) (lf 1134986279256653840) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 131953878499386) (lf 680003) (lf 680003)) (node (lf 1892521) (lf 107758515421232) (lf 1892521) (lf 1892521)) (node (lf 3539279) (lf 91263223513124) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 108856349229092) (lf 1597575)) (node (lf 1319055) (lf 783718697226534936) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 8855365002464456196160) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 1004406082942500914) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 963877532305375248) (lf 936856480001851440) (lf 5033517067)) (node (lf 31338833174565) (lf 7084306414808068325404) (lf 31338833174565) (lf 31338833174565)) (node (lf 123709085573265) (lf 105012487553032) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389615675) (lf 990900776048754758) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817673) (lf 1080971124630487086) (lf 8117513257211776352326) (lf 114909770817673)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1062972117002059788) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178765) (lf 747672308692598792) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 8265096203806836424750) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 129755190755364) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 990868890009927692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 990906273405468708) (lf 4630683653)) (node (lf 6509830173) (lf 1080959575597105176) (lf 6509830173) (lf 6509830173)) (node (lf 1477224663142154308) (lf 1008926169741606984) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7584211023) (lf 103360468844600) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930122) (lf 1597464) (lf 1062964968028782640) (lf 1206980094371930122)) (node (lf 12550791339) (lf 7822239228152575868956) (lf 12550791339) (lf 12550791339)) (node (lf 120410953392339) (lf 891817738707189768) (lf 120410953392339) (lf 120410953392339)) (node (lf 68726792364093) (lf 945870277333106768) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161191059) (lf 954870335869190202) (lf 14161191059) (lf 14161191059)) (node (lf 1458324) (lf 11274879016) (lf 1458324) (lf 1458324)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 74774575710216) (lf 3326229) (lf 3326229))) (node (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548445) (lf 1080963973643829302) (lf 1548445) (lf 1548445)) (node (lf 1990887) (lf 990896932522786854) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 81367618945044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 936839989743452198) (lf 9597689991)) (node (lf 352291) (lf 12885426200) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 138552827412566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 882810542942093372) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154239495) (lf 1080971123422527516) (lf 1062952873400696888) (lf 3154239495)) (node (lf 129754989936780) (lf 1134992876326420508) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995624981) (lf 122604674252808) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007727) (lf 1062970465587028060) (lf 1007727) (lf 1007727))) (node (node (lf 10182981044251920580612) (lf 113262784528456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104465887019174) (lf 8855446054063609479208) (lf 104465887019174) (lf 104465887019174)) (node (lf 12839492374438441861148) (lf 81371645861908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3522847) (lf 846751504521461768) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 9297942718657935556624) (lf 86322065875085) (lf 86322065875085)) (node (lf 70922862534705) (lf 864793387868880954) (lf 70922862534705) (lf 70922862534705)) (node (lf 1941733) (lf 990896932791222314) (lf 1941733) (lf 1941733)) (node (lf 3490121) (lf 7748515297854340235284) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926016521) (lf 107214061027363) (lf 97864319909936) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 16912449560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092016033906830) (lf 8855446079352376918102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 990899682979577924) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 1080971124227833896) (lf 990907372917112888) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 882782499154460684) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657969217) (lf 8707529810309797806088) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 105564793733166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 122608700391460) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7748299120674179547148) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615939724) (lf 119856431841296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 1974441) (lf 111063492804656) (lf 1974441) (lf 1974441)) (node (lf 3293521) (lf 93461709930532) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p34106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116e1fe845a88bb0ff422e44d587fe13521f4c3d107d115062c585408a7b162c29e453b8b1614ea29fc58b0a7d44fe1fe913e8b4716242d1443587f610d2916c3ff245947c612791f0a2ff0f548bf526b80961faa934c12900ce0a52933c19724cb20bc3a1c8650e85498e80b86b92025498601f840c8eef21943bb479f90ca1e7a92fc067046d497615f838ea4b71a2c92cc40d0f9a217a92bc133247d495639e885ea4a7019c928829485ef1bd417b8236886b01bc2f88434a4a303c4076802a881b0fc4206524b8b82007c14a4bad8b021c042cb4b158e02154c0ab9241239e492a522cbad148a289c1b38b14948b0dac522524f8d4e15ac3684bad94ba2eb41b48b3089a70ffc269524d87ae03a404b524b847a0e6c924c1a303ad445e2729116a48f08fc41b81d70eab1f0c3aa5239849648e2922c1ab0d4212cc29052438d520e427d9cfb3206a3ec426f90368b3716042cd46478c8e19142e752418b0208fc2a98596a25b033c100511b9fe2446c271912ca47f0fc401f815f24061032269c68109a548f60d780c903f1443631a86cea213358476d84e31d1d3f6e7ed910d09c6442291dd0a71f96138c86044d38292134a91cc5810e02165c8d983e4a46f0ff430e85ce87270f4c1c952358c12026c2d882bb10821e0e3da8782a46704fc26a5231802e007c046522f80c60a5a916c58b0b1a133a915c5ef0de948a615f839086470984191522787fe04fc2694fb58d520e4a7d9d2271f66136c7da522789d2138c820522587fe134a522ca4506ca297238ec8290e39254e47a88c106d6254a911c8bf06d62542910c0450125487e1b18183012548761fd85e90861486e13185eb0525486606d82ec872b0f4c1ca521787a61aa41ca5215849a033c09342ff87ae0bfa909c2fb2423194c32785ce88130fc420442bd84be026c15e520fa41e3cb40818f8aa41f04140838eeaa41b318c635854718cd482e37b86c0a41300ec903c5d5081d1f3641487cca40b04d401e84e522de459c0af473d90521cf2901c7cf0e7f1ed439f4f739ee63ddc2708f62a40316f42df86b4a3ff16d42db86b4a28f17c48a351fd8bbe17ac8e6447b8b12127c075847aa3f7125437e864123f320c48fbc85310a2199a8fac25707d50bae32083cf061a036c17551f381d2049a8f8c3bd07d547be37d83e2a3db160437e84950b3147ae12983ea8fab033c06487d500ce00aa8f4c3f10baa102a8f3c103140147962e980332315478e04d9192a3c3174c35d862aa3bf473437a51dd84aa472a8edc09f05751e4e16082c308b904ae4338792824b04ac10f8124a23b03ac0914ff9a23a0ab41538ff8a23b414c150901ca07340e42ed85d7223940e681c85d3207547660a484d686ab0f341aa51d78e361f1a8d7c3c9235d475601a840aa3a7029c22c51d18b1a061401581ad046d1e1643b878483ab16042cc81d5239f20b43a6c86f0e99473635286a30b9d472e0748128a393403c82682a11e6d0a561318294a38f029c22d514784c6451a8e2c61908b6115c01186ab0b9d470e1e883eca383083c08651bf8c820c1c333515b8b1e03d48ad51bd814e11728ddc6ab098214f28dcc3c50da946de0748124a36b160412591af0b3246ce3df8833906a20ca8d8c3cd06ca46be12583e6a35b01248ae802aa3571a840d5837ca3530f4c35886450de910562c583d30d661bd2101c04d08290806100821b0405469e276813302c146961b58369175d468e15091a19216467e042919d8ec61c6e434871aa337192c339426f84b61d841375199908e1d928cbc80d10ee1d028cac6b90c55464e01781030179464638287c4a31f1ae4275868c84e3096c01c8270a31b181c313518b84b609c28c4c6090c4d461e205862b230b1f24423c863108d460e35d868ca30307040b9517f830e0d823f1c7e310ce1f128bec659095145ee3f188670ec145e60128011082909b601d825f0bba09b28bbc11b011d45d62ec803f09da103a8b9c66b0de945c6272813502c145be2ed8270a2db08fc10c85970eae21dc415516b87ee19dc09a84baa2d305848b3c7670e77212c39d51658fc6219c38f51638c9219ca8afc21d06c5025e32582fe812b025c00780948c5b0ff48af46298c5a169c31451618c0e18aa8afc61d0162116a8aec13b027208da8adc65508f544c61eb865505fd0bf61eb82fc900f163c32a847e8fab077c0f480c9046e04e413180d30056077c0f491308eeb163c23d47158e2a1dd23e9c8290fa91f4643387e28e0b1c143e8477990ce1de2387c70f100d1e5e38787968e131c243e9515987f213f420951578e261e028aac62b0fc6219c421476f90d21dba3f5c3f90bc2105217cc3d705f11c4e38987ea8ef71dbc434877a882f0fe420b476d90ce1db28a9c3f908291e563ca877d90c61df28a8c8310e5f214c397418583020614015514f830605fc01543eb87a20faa8a6c6a7036614f28a5c0db0612043a8a4c5df0ce5451e0378296a28b1e9c43b886a87cb0f241f251438112022c0155141843a08940ff513f835e06cc22e513d843e089c0ff495989ce136c880490b84b609b244ad13512b22254186890aa26b44d448f83091151275e185831513ad44de89b9139227730d424a89f2a273123c2428c4aa26f319c5018491186d44d61858315111144ce033913180d608da897c24b07c5) (ReplayFast.packedGroup 6 0x92c380859aa6331bec98bc3e50d86212c3dc53158fba20c2989c8110a114c4603e810ea61f03541078668a61b20cc2c9530b849201f4984c59b24ca066a983c04b08254b5637f92d48e5b1d0c396530583464c0e0ec874d105a1652980c76b0f9d4bfe8a8859aa5fb1e1439552fb8116033409252f987c64a540cd52f7a29e0d8a97ac0e308cd4bce3598540a5e309cc1ab52ef8c66173a976c0cd018e00aa975c5410a7e12fc2be52e98d324b9e0be8508a5cb125418a929ea5c70c2406d92dea5c3012406952df87ca4aa408652dd81ce04a296dc64106164b5296cc0e925af0afc17e52d5a5624a6433248738d861d563aa8872a5a706ac350837ea5a306ac29152cf859a0b6a966c2b705b54b2e0749214a593018c14a5271a4e216628e0d1c103b14b1e2f58294a58b178c20852c384a215bc2d152c1836614fa95fc07f021d4af62f884328247089c09152bb834a153c34e852290e31f7c43852b98bae09c495bd1990c554a8e11f92a2a56b4a5c33252b382ae075a36cc1950e922072334c37f056e0bf2331c6690db2198a958c23d25554abe95292ad8f7e20cc2cd52ab8dfe0f92954c7310f7d4a9e07482fca54b1c041f252a3a3da473c0ec52a181d24a1294fc70107ca4a768d98598a51f1c04947529b8c7e106c23352998f82215a94bd2890b354a563a387bea527106c2215291a48a0242947c36b0f854a360d2869d251712cc290528990662152943c7ef0e554a1632582fca507195417e52818a2610ca93fc64305d949f62f5922ea4f70adc05a861f05b549e62f08410a4ef043c3998666a4eb1c3c3e552738d3a1482938c6c324bb212c41643ed87a20fb23c1c7bf10662eb23aec7830eb9496e38b882aa4a7093c8e1524580be018411b475b801a1d6a91ac219107948a608686650e671ccc42b521f8c9211f290cc0190119484e2ec925aa40f03740875205a012176480b51fd8df215542cb51ef89c23f028edc7ad0df215544198596a3ab192c17d47af8f5e20da8e2c2b706fd46d636085d30d851f5602487d485ef0f5c17b51b184be48d28b6c58122d9461e1f89186a34f0f5490f51a387ae484a0eac23f03a9465601991a2a31f098c929516f8ba6463a8afc5d32329452e1e491b4a25f0f4c92e487d8b06491243dc3cf243121e61eb922890ef098c8fe4875879247ba437c25b240921b61f8920690d30fc48ea48678c16476a3c9c3fd0f252196110915e90c700f48b7485d8bb6462a429c701236120d61fe91c4905300fc8d3426984b609a21f3c3c907cd0aee12f82ba889f0fd4227481b848e452a2ccc5810b310d5e1e6835684fb097413e427b84ba09ea13cc25d04f109fe12e827e85db0f3c176444b87ea112a1acc3cd06b10d4e1e6835286f70f2c1bd42ef879e0bba135c25b04d50c9613083248f870f2489743e387920f8a1f0c3c907c1102e1f8840a880f0fc4203440f87e2103a25cc3f7097110861f9842088470fcc211442587e6109225ac3f7096912f61fb84bc896f0fdc25b45238b06148a3abc7c30ead1f063e187c08f5f1f0c3d747498f861d22399c7c30e65086641a82188ea720d43a947f5906a1fd23efc83510351cc641a87308f6b20d43ef4747906a1d1a3d9c7b50f651e463da87908ed71ed43b547298f6a1ca23cdc7b50f350036414800c904b20a441247ff90521ffa393c8290e4d202641488088e23214c388485190a621423f9c8530fe51f7642987dc9023219440847db90ca1f6a425c86f10d9206643788188f5321bc3d4483b90ee20ea38bc8770e2d205e43b8816901b21dc40647ef90ee1fba3d3c8770f4d1e7643b879c9083212c42e48239096208a3d8c84b0f611e9642587a49043218c41047fd90c61ff23f3c8630fcd1e36431878c8e47218c39147fb90d21fea3d1c8690f451e2e434878a8ebf219c3af470390ce1c0a401c86710051ba643c86e8907f21f4374483d90f61ba241dc8750dd116c641e85b0907320ec2d8475f907216c23aec8410b611d6e41f85b084331d7410c47598eb608623abc75f04311c663ac82188e2f1d5c10c405d8e2e0172388c71900b90036388800c8e1b1c34006470b8e160032383c70700191c0e381800ca4df013427f841686f30f2c1bc437d87960df21bfc3cb06fd14862c185208a0f161428345058b0a1412284c5850a1111962c3846488cf161c233444987ea1122226c3f50899111e1fa844689770fdc25d45978b02165a2c9c5810b2516562c08594975b092c5d6524387a6490a1f6c25707d948be131922ea46f099491b4fb587a63ed2919c3ff246547b612491eca35f1c048d751d387fa474a8ecc68123b146f61fe91bca2eb0fc48ba42718bae09c28d5c3cb2355471e1fe91c684070fe410151bb8b1646ea04bc3d7012d49b60259152a29b15ac8a65159809a456217dc3d705f50c061eb830088ff163c23f45398b1614e2209c3f9082510461fc841088bf0ff422f445987fa116222bc3fd08ad11e62c7847888ef163c23b447d8b1e11f21afc3d506bd0d8e1ea8362899f0ffc267439787a60e5a1c8c3d307210e3e1e9838e852f098c14b429384c60a4a14cc2630531135e1ff84d689a30ffc268429184c60a42219c3fb086514462c6851086bb0f541ae436187aa0d8219ac26706690b3613282cc88630fec218442d87f610b2217c3fb085d)) (q (ReplayFast.packedGroup 6 0x26c05e54538b3a12baa28c90b0ed21f34205544f87a60f5ca26c61d01620b32a24c5e12891512e9f4916ea89332941ea83d70bd60a640079152a88f182c2255445862a0c345bf544393da27741858a02a88316f422d519da33a021aa1fc58701c608628bec46101ee45f2a1ec8090ed1372600687689b7f0f541eb8dad8be201bc14c4da98c2246f2696c5d7231646648b04ca5994a36b46d491591a5936ee0478d638032034a652cca51b7e358c2738dc89ac7358c6dbc0410bba36ce20787cf19d71dac8c54ca59ac633ac6db943d1b5a1774020918b0ed21f34207840b086e10f46d98ca50bd20194219850b1b7550f66d4926f1a5950ee3b087690eca1f443938847089602f42468626a82f4d3c0eb4ceb9b5234b46b1926f1b5a1774020918b0ed21f342078da91a5a49bc6d68d63008217748c587690f9a33ac27d8db3282e36ec09f840b08723294022943982e607d419d4dbba87636ea675cda91a5a33ac27b94129b6b142c28d4dab8d6e15f2675c6ef045236ac90e84691b6a15046754dab9b5234b49378dad0bd236ec6b180410bba462c3b088030dde08a400c94390a8236aca1dc4e11b9150e66758db508d211626d5c3d307aa11a4218842d0032006c281845908b614742e284b7066a04dc6d5526f8bc249ba675cda91a5a358c27d859d22b215d46d681c103e617740208ceb231650de04e9428a86b11a43165433809250960f981729b5336a4a128dc8a86314948de542f8a1650b60328432a837027c305844ca827142c9ebc59d0a3536a66d4876710824f5c6e4941b0d154f5ea098d629b53358c01e918b0ba217746d693e7194a358c6d493d6a8571f34207517780ca45daa14c7690e4e0302025c04b2819509e1738716a83719e4a0d8daaa84b136427692791b59508e1e983d5284305243408334a83f184431c541d8bc24f9aa0dc3d307aa19d433b8335029236ea966c0b525995066420868aa82f0f4c1ea813d066a1a046dd8dc909c245646d654158ece210434454138bb63722a08c269281f4fe405e540d8bbe454aa05c84d0ccd50262508128a80f19e40999403280b0d9c92a54018cf204cca009403864604ac42c868aa8030da492ac15f24aa1a2a9ffc09b01814ff62ce857ca7f7182415e53f98e461d929fbd3eb12154fd601e815f22ce242a9f9c50b244d4fc628593ef8bd210ca9f6d18b27d71a2c9f4c8410ecd4f9e0239152a7cb19e43454da9855636a29c3c641270d487e250921ea7c70f2c34f883aa5bf1bfc123831525bd4f86132826305f54f7e33f86f4a7bb1a7c36153db86620cfa9ecc02b24a24dba9ebc03d04d14f5612a84a30b454f4e17e82ff05860a142e753d18c82124c1868666a79f00cc15685db279b021c9e5d19d1215497637c925ca793091403e84912675039e07280e700554aa695483e6a78f068c34f837ca42f0ec490b53c58df2151c2cc53c38e024f029a6c24909164d329e0c2490922166a9dfc69902fa0d5a9dec55503b14eee2ee840ca6e3068c1cf937090e70e7c4395371a6e24c7a9dcd14f00560ca41b0475190a21d428d6c0a504ca46b29dbc25323854ed62a7854d18f52bce247848315e54ece2448adca763061c28853af8a8e28729d6c69d24e14eae122819a8287051c0a18236a7532cb45b1931f15514e9e53f855514254e9623f84a4a7472d54593931f15452f1e0bb8179178d4e86008801901254c261229308a73f0ee48f5539d83620eac0fc539b87a606c411b539980fa4d0a9cbc65501ea11f29bac17d26e94e561bf933d8f521ee21d9c3b326794a9612592a4a7271e9c1bf52d18d424b429b8d37103b1470611d87310ea64702086d15102191e4e32a928301ea0bfc3c98283050a10cc23f52298dfa0924914539181e20a2c17f5341a682043297fc24925fe043a92dc58102f2496c2cd40fd83460f2c11d80fd03a603ec08087190e86064a07ec74f0e961d0c38b80fd03254dde32a9376a71f0be4116835ca71b01f40cd538b8952168a9c4c69d0d854e1e1868664a70b4dc40eb5383808a023a9c0c17f06b94dfe3f98830a6fb06b40b381faa4bb165c92e86c0a4e31be4938537ba4a20bfa9bcc3ff07fa14ea9bbc0f505fd4dd634c8354a6274c4c3f85287a50e043a9b9c2270ee94dc63a987ac90e7068c34f887303b14dbe16082fca6db0f2c3d3871706fa05d418f8360a6d7089c29f534985020be41168362874f0e9c9a45369857e4a0e07a9282a6cf1ca43e75365801a1e029b1c2d323354d8612885a2a6bf0114922802aa6bb49742cb535b844e04a29acc04708254d5e3a187bb07cd4d5631a8672a67308fc0ab933924814a7e125929ea6a706f41c9535187ca07649a7c7530f7d4d3606e810ca6974c0420652298c7e03749145349857e0fac10d821f26414d1e37592d6835f06b40d79142a3a3167479d479781964742386c7970e194c760d1931ca68b06b40d7802aa63b0e7c98e534382ee066a9a0c72f0eb14cfe1398362a4ef01fc93b533d8362485a99dc59b267349940ce53378e522122991c1b126454cd6032808ea667186c16646d38d4e158c36953318ec2462a997c0db0c8248a2996c2bf25ae089c90b532b83460e6c0ec532987421bec1f253278fb6110a992c5550df216628fdc30d23f54c8e15f9321a5ae1bac1ca531f83464c7634f837ea637) (ReplayFast.packedGroup 6 0xfc0b080510e061cd242dc3db1aed1e461e983d707a22dfc1ce8b76874709e46cf942300160e8c69383371aee35e42e28d9309c219dc34588610f22216402494791ad208bc37782290f1e182c6c380a71b5214f40f980d301ee35b4151947e8f1f1de4a3c8d690f1e08ba13cc5c528f235a4a118d9309c219dc117860904f2002c1d18d27066e35e435d868d10b21de43c7d47b057509e62e294791ad21824a118d9309c219dc13c8d27066e35e435d868d10b6211c8f04279a846364c27086771c9e217c34685c528f235a419885cb2846364c133822f04e60f5c35d86b91af236640fb8d771ada0a8c172878f04f2010c64f82b5031e287a3c7d4791ad2182404c82bb1c9e1e0213cc22f28f235a417282a3007e138433b802b00a2034c72780f70ee61e3c13c9405062d51ee1728d6ca30b1db413d4e79863239e42ec8d7a9cf3368c18cc3190bba176c7454dbb877e0d0a6a7c0431b7534de009802101a532fe20791850c4d0c6673c80410632508c1178d37053e51ec6a78d5d09c232faa3dc22f1a6e0a7c73c80412846242c3b487cd22ea51ec2718ed6a8f708bc020947aa9070b9418d4d379cf20c64a418d369c9f1f348ba4d379a6e0104a118e4f09c632faa41c22f053a34c4117829d1c2e08bc14e80412846462ca408e069cf30c6473c8d3aa90319dc27293eaa307139433b91829cf308bc6fa829d007a508c73c890b0ece2104745945189ca334218cc22f28da17142db833728a233f47208049053e09ac3b087650ef21e34a3c8dd71cbe08bc18c80f71bea51fe17283db062d0c666fa94791bae397c117825d05ca0f6c16c8867063239b432c8da9014e18e492780d2a8a308bc020945110c21dac485829d053e37baa28d46d0cea508ca288d112872348218cc2e5063151e61e983d728b15146a11813d28f20104117945128f70a7c65f547980921364a3c84d90092138427394251d9951e676b84db284a3b82a28d46d0cea3964a28868aa8cb08bc14f82a119615146a1194499cb21384727543989c21a2a8bbc04322ed3a7623484a89c8f0f4c1eb861328b136fe28f844c9a8316fc14c4d1784d6340e8cc86269997503c4854c93992600d40178cfc992732e401d8c92995f018c9c14ca58e3e1f4422549ef861a189a3d9c13522e21a342a784ba8f630f4c1eb947c845f32941ea83d72892486c159822f0f6627bc3d88c97808200d464f47b19b4617741ea83d724360a6c1598dbf12161da43e687b11bf632a421c88688f6317741ea83d724360a6c48587690f9a1c741ea83d724360acc66d83d507ae17ac14c801b00a2003c90d829b1b7e3a9c21c8085081a040426c8d2102e607cc0f88ee10676136c3d849ef845e3a2a437c5c505991ece11787b31d151c6e38d876304d11ece1ea83d724360a6c6d18d5d0082177448587690f9a103c271833f0f63508c76b43a3826604d46b894231b2508be72383d507ae17ac14c801900a2003c90d829b056636fc11783a30bb21ec46c08c9f1a4e10e401a818f09da51948eb840c8f631764020890b0ed21f343d887b3031e350421c840d09c2353ca11833e8f631764020890b0ed21c7439e87b101ee020c64b84ed02be04cc09a8caf2846332a3d8c5d90082242c3b4871d0e7a1ec43d9cc9709da51423d8c0871a0610e40698d41038213b40b143a39af632e46fa8d3b0bb600cc0c7890b0ed21cf438e808301ee040467e80d3038221bc0ad8e790266508c710422f9c8e0f541eb85eb0532006c00c8051001e486c14d82b31b7e08bc3d98e671af632e46fa85db0066242c3b4871d07461ec4042843b1ce613ec2ce851b287214423d8c0f7020233f40f980d28747176c65c803312161d9c3d888411bea006c00789ef1cfe176c74e8d1703e20e8c72f4e9d8382345e0b984d909e639e4668c6770d1527be2ed8cb90066242c3b487271bea33f408080bd13c7026c04e8dd7289e39b23d9c3d507ae17ac14c801b00320144007921b05360acc6df85d913c61ecc26c84e709c236646688e0d1d3a3b3402084392846242c3b4871d02e6021419d810103e2345a3d9c5d928a200d4a3c840d13de1f3c07b876b0f6651ec4858d6d02023392a3dc0d3038207c44858d791ada36641d1c3db0d7a0e8aa3cc0350bb210e465f8d80a8a3176464f8ee5808232fe485942b0ed1278e1ea83d70bd60a6400d8051001e486c14d82b31b7e3b944f181f309f605ca4f7c03513dd278e2ec89e31b0235b464f8ce5006a10e408089ef881a475c04249e38466088409085d907aa0f44020890b0ed21c743e6840d197e340c03e84fb13c60d9c4f74cbf87e232fc64984372412331c66b859d0ce212ba772c5d909b21384772817303ea51e4020890b0ed21c74a3d9451199551f617082d70c260b32a3dc33b284634447038e97020210e40424d039a06021aa3ccd9328a3508c19d4d03810610e46fd81011a053b9626c94249c8f39041ea83d724360acc6588d7700820a6c6df8e4708721774a284edd9dca139c76e547781ee4e0aa3ac5bd0c7150e6a119438a8e70f0431c547190c21dac135546f80825142a36c3d307aa51ae09e8334a8d3046c9c154678c22471a92bc4ed24ad519602a8086a8c700f40c782ad279951863e6886ca8bf4d2c485545d80aa063c043545b859a0b62a2cc0a50599515e0fb82d8a8ab))) (q (q (ReplayFast.packedGroup 6 0x37e023804d1dde136401680de82f745c40e8873480bb16a42ed927909b2017412d867702f5038602d827a80bb01742d485db001a19dc93c84d9008e0134016801123161d8440184bb0a3a117477b851f01c1072e675880a80bb00342d4927909b219dc2ed802d009a011c09a918b0ece210434686b70ed21c9c00585e109f23bf435c8eff0c7219c47788ef9020a02f2006c5a924f2011c026802d0c06003402e81351dde3bdc42e87610fa209dc070c4f91df9017693c85a9001a19dc26c8047009a00b4007805d1dde3bdc12d85db013a4cc42de860307ee200c3af87030972140c20f8ef480bb49e42d4800d09b2011c01680e10b52176c93c805d04c219dc26c817ba7d6218a02ec04700ba05ec0e58e470396176c33b84d910c21a2a0e5c047001a180c33b8f13039620143f3873504ef02746df41cb89b2011c25d851f0e6905ee12d825f1e32184c782405d801a1364023802d00ba096c070405d8ba6180c33b83f702f601743af417b805a003426c80470ec2218c070cf1301bf50ec39a405d80ba00b42e98d71001a16f433b84d9008e003c1fb8803097612e4281843301be0384381841f1ece525427c8f6a81c302747a08f5b1e4e3d9c1c0841d17d1037e2c187d1079646ac35081ab0f5a1f7c06f8703013a3c4c29181d122d1037e0bd841f1e223d9c8b491550396038410c405d805a174c6b886030cee13641fb825f01be01743af40df84be180c3b0886301bd017604d825f0ef20af402e82ba801b180c33b84d9008e0134016800f07ee184430e8711063e1df47778f191e0a04d42e9825f013635c400682bd0576037c02e875e81bf011c421873880bb0fdc4018703097612e40bd80df04ee107c8d587a900b91c46388877d89b2176c016867727d91c46007802d009a011c26c861d0c22180c33b8ca11dde327478c8f051e1204d42e9825f01361e541ba800d05761c444238739a2be1cd627c8f168e2304d433b83f7100a1ce441c870b097245c40bd80df04ee107c0e58710801b16f430183f70f021df4404800d107212e4281841f0e691e56192879527f51cd62198f108b53011c016804d1e0204d478d927909b216a47bc8f7722d116a60238f6d1ede3c6c12d804d1e0204d493c84d90bc200b400a801107f20fdc308845d0a3a1cd440184bb0b5219d4a4585cf1ebe0b44794809b1e461c0a39ad279008e01347808135005a1cd426c8f7702c13db6023804d1e0249e426c802d1eda50ee04e813503a2147c0b087350fa2200c22685af09753dde0e88f6d89f23dda791c5eb0bd23c8c02d8f6c8eb30274303943a8e4b058439d87248e231c443ac5169a2d209c2a4ac4e50cee04d40e8851f22e212eca49c8030e693bd62198ef4a923073c8b8548f8d4e14e2a46c51f18a1522e0e791692315522630e845ca90f0f141705485820604944f9547f8cb251ee2ce84a4a8f3040c061546d8cb212ba8bec60722aa50148be8626a8570b6c17083a90599501604e80bca80715cc0d9857ca6a315cc2be931f8366150291fc1010179460e35c8558a2ab0274303844a9ae3460c0e7885f0e7a45c23b7cd7112151c1e13e876f0e0d39e698f86fb267a0f8a727c25b1016391e3b588629b67202c6d1c73f02bd367e2da85b308d210c46ccc01908b5364e04e860722aa112a6c3c2c503720e3a6c0d275081d35e614e890a9ae31dbc3b14d698a4a48ca693c5db0cf2242c191812b0ec133961a38e40970709e419f4b79a56e242a510c23d26a11e6609b879890b71774020918a8f3319ec25d478f8c1218aa3b9c0411b651c5630f82d8863309e46bd8d7719ca0c6438a8d9309c2368a38ac33b067e136402481f10b6304fc0b943a3957a2ebc1cd8ba686330c642ec8da28633339418c8d27074635c411783470092368c19d86790d1607c442c8173025604b419143a39ae20c646938da3074613cc6c943a38cf208bc1a3813728050c666b88ce50f1e339418c8d93007e04cc11783471ada0a8c3cc8043074636343b985b100a201946c084370bca103413e87150f9d1dce91f84371b021cde2f4942e8747339411783470f32010c6b682a3007e04cc1d185b102be1cdc3d1836c87471e64021822f1ada0a8c01f8051003201946c085e504fa1dcc39e83a28f3308bc6b682a304e60f5464f82b50f311e3e6b8822f068e09cc1ea878f023635b464f82b505461e660c78a208f1f35b46c68d71045e0d1c37983d50f1e367c339865d17951e3e0a682d506710c6601f8133045e0d1c33d832328561e6213cc31904f2368a2d8c18f011e327a1d1c16102be07040c780d30236327a13cc3191cf23394a118d931af609e4a368d27074635a41678e471af2367c8c18e4f10bd0e8e18c94231b2619dc73c8ce51af6138413c83d307aa0cd4096801b0d16138433b83f1045e097442c88410ef2200c25c84bb0a0614741d191bd1b0e51ec43343a3845e097430185bd0b6210cc2f28d8084f3508c6c984e10cee1714a3c8d6904f2367c1d1885b0d1a216440184bb0a3a46f46c3809f0c161e3a42dd4231b2613842e294791ad20cc42e5822f07a60f5c6b682d505ca35e435e8d9910b6027c6c38da917060e741d08b790ad22ab25c1c3d307ae0f445ba8b83073e15a4557485b845e0b941f8826704ba0f4c1eb83d110b62dd41cf8aaf03e603240688d270056) (ReplayFast.packedGroup 6 0x19242535541a4ce1652a9fc32722fd54f60c3835ca9771504277857ca0eb1644a5d505fa0ea0b9482f450782fa141a923d2470b3154ee8e78596aa730cd419f5537891e204a989d31308cd54d61269494a32f465c0cd55338aaa0e84a7048158912204e12295208a1305dc20d86990a12204c40a87f30e924a6c104819aaa6308340ea529d8e024a743e1552fa52a5232a96c6fd0b35164e37e8592aa57158c29f552989065392a93c041081d54968ae8188aa47301c2428c1caa431bf4a69859aaa3f1c04984551d828a08daa8cc0eb2a31546e37e848f2611546605180a7292a53f423c55178bca10923b7c76f01c154560c38362aa2701044855185a30a1d82a88c01b011d03862f280e0aa1f08f41d08874a9f30484a7c8124a7f320643dc530d8072081ca2a517b8072000c103d3f9121508168bd844c83bb197c986885483b7076c10281dc833b1bac3674199833a081c0cc550d841a075aa85c555264a473c0ee550989da36daa83c43101e20be2a82cc09177e0d9c5375503836a450aa80c381067d53fe0358296963f28c459d8367163d4be60b9833e9e070abc1518f02951b2a3420d8a82a07b090c97c4c1f80de0a525accc09183e120c6134b4596b22d12819cf15207a40caa7ec06d0a1e10caa7dc655094953e612a84a4a9ef09142cd54eda03a53b4785477b82ee4c2213dc77b04f553d69b39208a9e7167436654f188de01bc21854cf8022533a993d3270fe140f621c903ca9df106c9498509101a1f62a76c439203d4c5698a859aa9d700c478754e9a4ce166aa73c41b0a11537e125848129bd539612594dea9c708b409054e1975a46cc3e154df8e024ab43e154dd8286135a391c28106c5030e235862c817f1c8c3b840038186000c05f54d9806a5362a6dc0652439536604291d710d1535e0d88392a9ab03a417c54d39062214432f54d185e6195aa67c019011d533610d82270241532e12681f8a99311ac8e354c780ca10c2a62c59d0aed530e0b0800b01811f5613187d4a92f00cca4b545f8926517a68bc5d71a2d4f669f093d8a7a748449e9533b848a4cea92dc24524b54cbe186932ea30f17548c34d718ba635c2a3cc02f28f14eb62a393aca453123491453bd847e4ef29ccc24127314b6e37f92daa5c7091c971530b89224c2aa51c5e729450436124810ca98300e448554bf807a242aa48c037292150fe01d840ea2c317548b053b5879e50fa991c54927690ebe1d79322a537121494d52e584924b92946c54d25193dde2ee8f76a933060ca4c53c7873e4f1a9f9c4f327e54ca611e9328a64b08fc992520987e24822433c25f10cd218e12d88628f871c043e1521f81d6487a8a6c58b229952f610d8227024d1dce2ee84e90ee552ee5a4848b16a152e604d94b78c120aeaa5ac52508b952ce0329220a963179c37a54af8ad252ba20fc2bf083d4d862b29360a95f12fca5554ad8042004c08e81ef01a552ae0d9853ca95302041b493aaa94f1bac3418646a94b089410e81faa94718342ef85cea94317b4218549f80d208daa4ed49d1402121c625549d8922120c4fc549ba93612442478a02a93728042498c66a9330a1c1b1549785424f2e9e58082a92b163c0758236a91b090c0cb49af847a091c12189aea9172084402545f8c7e20e2a2ec64d0b9d043618680db092a04348f6514b8e02452aa1dc0dd091a18fc23353e98dd61b329e6c2550946049a9d9c6a9064e0eb41c9822506b919a60cf82270cd14ebe11f81d6a65708f49955317975a0c4441b87c1235d4af62318c4c9bd33aec64e8de8a3ef19e41914f138b12163c78944b989722bda3e9c7d30ed14766018945ca35707e43678576886b16342c784349bb751546ed4b5996be120c5ac5195a7d2242a8b4c04128bd457e26d948c9ef3014c9e64f778082102a69acd530e7234d27b7c4fb0ae93db602991949ed702d416d4f6789f63bf27adc6cb0af13c662318f189e83070435b85768f2b13dc3ca478384961c043c183e69b63122c06e92fe886b36c421a8e6a9e53018c0494ef59dea3b426e1cdc3086a3a82791c5890b1615347914f27a5121992791c55318c11e6628f87989e37162c2c791d29e33016c2f284229e27046c2534f098b121634782c4f90a353bfe26c851a9dfb162477cc58d0a353bde30388050e1e1f9c3e5844d000621b277ac4f30f29391e2c6858f0a4516a62c482230456162c2ba85a903f136fe2f18da389f2104267ac58d0b16163c22c8457004233ae2e284d6997f368c3e74c9d8b16163c058861d08bd2bee2c4858b0d6e15e257ac48914f92b5e18a8ad6952b16342c58738952305bc0fe428986c20d8c19582890b9d2a3e2a38a7e80bb017454a8a8f0aaa2a4254ac5490a9e2a52579d1f90b312b5e37f863f048e123450bc83907cd1c2e391870a907347dc3de480985ca09ea3d4c58d0b1604b409a81331a2a33d434084d68f2b16342c5877d827e13423afcd1519ea1ce61ff91d88e6b162c2c787118c22115a2d4c5890b161b2c2b9452380ca10ba25ccafb0a8e2bd220fc6b3037a0e5220ec3a1073e29421fbc6fb0d3a4c5a15ec60704ef175465f417b80de4af2091c3ad1f69037e57993b315ad017650b93af1431011e10d8122801b49e42d4800d00ba011c0268eef026a19dc26c802d0022037c789845d0a3a12ec405873f02f5)) (q (ReplayFast.packedGroup 6 0x195437592cb0ade1b42329d1ef03ba03a432a864b07820b5c179865310ca565409352178dfe0f9a7dac5dd28dd194e0ee91ef07820b5c16082bf01d2553c32a86530c9653e4044808b1f6947be0ee80e90caa192c8f784a5023a0f04066960d2abe0d0a332c6ff0cc947be0ee91ef05a60acca6a51ef83ba553c329935b07824bec06382d3242e535414082831f6b580c01485cb177f0cd419d4bbb977e12245dd41dd8c6a07722c9d1ef1f8907769db861f053603dc37986eb0c763ed42409613038209341e180cf2be60d0c368814d22b20784aca85430ade52540ba94e300e6164c95a8c152ac21bf40ee52b5a56a0f74aa08bad2a4258f2aa0d5a32c6e0d9caea52b5a56a092caa0952114f94ad6ad181990e8a214463386ff0cbd164eb1a92b5182a55842c992890cc5558653295ad2ac14ad6b1d824b0e02166c95a963d905e1d0cb1c8a7cac7758dc37f8665109e1d0c53d963984860652b1bcbdb06ce2a4ab1ad083200a42447c585d922f5584e7da860d0dd60f0431b86d106860cec2f395950b3a13ecaab846b08de146caa68574abe70f0416b96172be6584c01295b0a55b4ab48d74fb58c1a58d41e19215019e039409282d71f6a0b32b1ac6eb07824bec1a1833b0da213ecb19c13d02e558c62448c2cac5f1bf495a4f279e4e1652b16c24b255f1c04957562b8dfe1982b14c6ff0cc2589e94c92aaac4b16c43414289aace0a22b11c2c1018e0b6a50cd5b7048608f450c56218d3e068c361561f87820afc19792428eab02d416b45218d3a06942a785208d871d54361561d857e0ea416c52cb894a4b2ab01c3c10dd600acb018331068204fc341561ba64a1ebc98e5539aa720d0aaf8c61508d6115aae4c6f30de2185c16695c9015208da5d1cba3062a57c2b0ccf9d02023d32b0bc26505ad09f602d827cac2b01f40cc5613aba6528ab08c16f04014ace2ab92b2a28b451498e560f8086034ab06c6eb2c1715b43685609848608e44df4ba3abe20c245d156078c1a18e2b02c3a9072927c6125859a93bf277c4f856038c1a574631b85ceab775744015525f8de61bc4add925f0531580631a95ee90e7197443955ff83da09624dec30b137957f60a484d4abf73d5421c90ecabf352744f955f7876a0fa2af1d5e305b154e61d49538abeb0c3455755f38dd60ea4ac3c3272b0e0e4aaf8cc2b061a2e2aaf7c3c1033957b60a68342abd7125460b551780b6545aaf4c043011d579e10d85a2abcb229c1858892940f2e6c1848c1693bf277c1858a06971f2e3c18a830d16f9578e05280d2abc3005401180d2abbf18243ad55dd8c12461aaedc32b0d05358e0078d62971f2e3c1848c08abb30efc0b281f8aa9b1bacaa655d7813a503aaa4d54914f50bbe07182eeab7f0f041704fb587820b5cadf94bd2bae3ed29aec55526b9361e1d483271b0d575e13382c5065a450aaeac30b16dd574e195833aaba31bcc37881412a39573e1df82e0aa0706e4a8155cd84aa03ac24f8126ab971bfc1f155c9815a56c298ad3150885571e1338145228556fe1fd95beab8b152460955c1ab822bb4ae1c39d15895706a99839b17f10d4e0bb835295870e745614b9f86162e7aadfc3fd2ada56f60758478899b133434151a1806646828cfc033233e09a2addc06b2b1156e6635855515d556ce24795b2ab6f092c11f8245141d56d6a4c93b8ab6730541858b98ab63185c16655af849a033c09055ad984e091453255ab8bda10b2a71c21d29c5565e2d99596ab53007400c800f050e453c03855a798562b4c1cf8be6ab33566460055a39526568c53155a5aaf22b2aad1c30b147956861e0910caae70874ab9559f94c608e4568559d8cde0492acdc26505b5566661b830b1719548e30b82da96b32d64a9184891819542e11f950aab2f16d432b44c58dd6172c34184c5005555b62e0956cab2b1baca3d86d0ab131bcc37586f12b11564e30a845aab2303ac252558f8de61bc4ac6c0a3014208da83ad0751399562e0348430ab1348ac14c535b84364d6a091c3270246561e1128360ab0b305460684831801560e0108172ab03089c1cb556582ae155c37c9564aadf0874ab75145a28a4f72abfc5532a8155f60ba835ca2db15240d2916caa771554a9d93bcaaf7161c9f15579847e068ca9687af06f153ee32594faa9af0eac19794d6a71f09941318267271d53c62f694f0a6ff120c20d937f0b3553ce2f38600a6ff4dfc97a531381c6120c989466d8dd619b4a79557784c60ad2a86c5bf0b8a195a1dbc3b723e921d60ab82430742155c43a87bb0f7e1d0c3a9950ca6a70cbc9a9557586c20d7c0c18294aae708b40945571853a3ee2ab7c22d024d55b62e38656aad706c41d59569864e0e4aab3c26304ce0d7aab2c2390b2e20bc41687430e9a5436a868196aac74f1c1cf81a327093f4e7eb859d1fa55176328945caac31654932d2650329557e37986f122ba05ca284c3670a1155761409558aab701240b9555986560d7aaabc26707fe1a042e7555587720fa2aa9c32b06c155460218092a4cf09140ab92672481553e132826329a955362a082250a2152a60bb94a8aa97038c989c17d26251d563aa81d6aa9329a42418a72aa8f1a7c1bd535da6ba4f72aa2c48316914c4e20d869926254c262778540a5931be49845269a59249a23c5c78b0ec51c2e38580c0aa87) (q (ReplayFast.packedGroup 6 0x324670c89051a4604146d28045008217742c38581090210dc75494b300ca536c14d82b3011e5734075890b2262049c12987690ffe56cc24d49059c320114648857f09025c0c21b8ea929660fec03294db0bd253f4a1682b3011e03aca8a8dcb2262396c08c9519235a457411b8de72286571c1728905068e38e2b81cda50bba161c2c08f772dc61f1c3fd8499062651bab71c5870b025b8ab80c1071c315bfe21e91591d195bf633d83229af317746bc56fb805e0212972c55507424b92b7cc6fd0b311d7612f875ca53b092c94e55f9abf230d42458c2cadef0f5437a52ef8c5e4bbab7ac30f0dfe57eaa44c0b129115bce32586730bd25b84941915b0c2602c422e858d0c960f5c8a492372de34f7cb7386ab0d055bbe25080e9012e17c603785f0addb17e42f985ceadd719242d1821f08f944ce89982988be317c421853ed8bb64fb29c2c1a3270a4c72b74c01901da0a5c04b56e78cfa1bd2b72c6f50cfa144281ac4dd206941062709040adc73ddc3fe8496adc348742f4958b00de025ab6fc5eb052d5b7653489f300f62cfa3fec7fd0f914afe1878247090e4afa9e6c16502d649421bdd33d06f549fe071927e96e30e845b85363a542128c9b193cca55b1bfc125848f25591cce24986ff10361ccc9e856db848e0d9c9ab9398aba318c4ae852a9848e4aa28b2d40522ca4552954d2a9021d5b6618a9216a52f4a5c8df538d84824e3294ad295242d5b5e593831117ed5b5637e8249092a166a1dec3bd23d55b4e05a8b82a79b03a49e655fb8c82036c93b50f7abf643dab68c439214d5b3e846908f0d724242b66c17b05fe1954ad556cba7c200ac928806305fd5b261318300ad8f005400e8090ad8b091cb34545f848e0f928b3c2470dfe517c1f2415b807a242c8b3815aa7b7172c2e693db00555b0eaec8476ad8316fcac55679acf2428c86284ed1f8d5afe048805f00ca11f2b5ec48d25bd576621980690ee9532e10f8227019e532caec816b01cd104e0268412ad77186422b56b9862218fc2428666a8b3516416c56b7816a0b72b5ac3c10da95ace12592acad631bac33956af8bf217cc8e6471b8bba138c09a93f482c7040438d808282bb058c002815cad5b17a430056ab84b60a840298dc99b9209a2b54c2ab2d315a9e54c8aa906162a7a54ec39d15395a962f18638ad472a7c59e839f16455a861ce8b04acaf0bccb2b569f8dfa1be4615569d9906321c2a78b00ad3713b49a54d71806e35c291dc2c52475534630b94d0aca707ccb2955d58c3e5752b04c2412c1154ae353952aa6a71acc9a952f58c864bd2b4cc5d72981535e35694d6983f17c460f54c98c2a532293bc49324ed5a5e375964b0d9d5656aca952cad2b11bca50564b8cd6592ab49c6cb06855a46188830b16195a3e12a85a2a4cb0914932568d8026006c049568b8bce1784300568982360b82b43c2b10eee1eeab3ed67d15455a1660b8bf707362baab3ecb2707362cca4d1c99b134612cc4cb5139acfa44e42418c4cac3f02b41c48145037d4846b0f9210ad07005400e8092ad030194a50567f8bce195ab3ed13918cd59ee2f193e687c3066c94a83e0acdb17b423994c6acaf018cb2b56518ab2496641087c89f4713947d1523b83725812347c5d9007e13b492c868e8b2759442c9923a968b59b45a25679acf23f2c2738fc0acf313ac27490a6908b1fec4228628ab2f565ca794b29834a068c594567781d20482b3ac39b17e907761e086eb03ba1b3ab39c5ef052559c615f9604ac5758ac90b5645976a0da45324ba1ac8a0c0c1888ba08ebb182c3ae88669e4f1bf47934a31946228941858a1eaccb599490b54d38dfa534c2cc4b2d965a2ceaa68c5ef29a159be5148b3306ce2c5aabfc23f02ae55fab36cb5109122d22b35c1790a0958ae94c962aacd3599495556678102066ab18d631186d599694c8664a88f027ca235301a602216a7bac4e709b63dd2b31c6f30de2050c912566189ce36dab2fc05b0eb54d2e42d85dd00824d2a7eac03505793f467e88fd909c23f5278ec2ad1e39597642d93011eed596e1a1963306751dfe420877eacb3176c86356578bde0a52b2ac035242557be27985b0a40b48142ed85dd214d440631b95ee9df73bec27684e322013bee87684e521cd3bceb2a8ef31df613847805655acaa13b42718f74acab3d942728f60aca7012427b85b0aca348ec27284ed2141593e33b868cac270a84b0955b7ab6e427cb278f30ab6f56dcb2784371e6556deadb8f36ac9f10ec21e909aac9b57bc31a81dd83ba592a981c23f2605592e2f396498bbe1802b23c307146d59166138307170d2cb6596839b1551590e3c18c00ac832d4c1818b9aa92f014ca4b554187365502b1fc95b2c7b2604247898495e71bf4579563b98020dac534563596a612145a4561380a6175c8d055bb84ce56eab06c03f09da484aafec6812bf9504604d9410ac0700f477955f38bae242aaeac5d5207156de21c90a8ab5b420c84284391e59568e85290ad08723cf2acfc39b128907760ee95eea56b0f043674a1994324ad2acac6fd23f1558660b8c15091e3002982c23f260920e637f88392561557e2a48c50aa83068c51052cb98aa154c57552b5ab6e567a7f6c14309a13f867f684e11fc147be5d5836714b12dc60d28549275d194e1b38b7083bb077432586530786) (ReplayFast.packedGroup 6 0x3416008958299bb21a466e8905000214946828da31cf6139469e8c8b0a5615fc2c084531bce36540228cbb186a10ec6918e689bcf58f44b34d9587fa06142888d2388e61bd266ecd0509b214ac000841110d2322c66e4d058a2e14546484cdd8c9215fc37a4c918b02314a434c5870b02145c62548458b06160428b8c609003160c2c08c608ffb5274afc47f9a8ba11dc23e80a701e600aa3f3d43d0969156601d808d0fc6102a04fc5870b06027c305844e801b454c93693e70822325400685588003178400047c79abe379c224455989e2333224cc01b02e5125e3b5827084df0b5473040018bbe1f1c000890504de161c2c08e87093215643fc8e8d092d15662da87d11006357c73794310ab239ea24cc00119fe0004743890504de161c2c087e7093220043b582711af91f9e00087e68f8f0004482826f0bbe3a1c74086b91bee161c2c0865d108a125a2e8c0491a7909b6980840a811b161c2c18cdc8003241413785b70002177c3fe87c50f9e09b43e8876b011a33646508d5f008236946628ccd0a4a3bdc4318c98811b1f1c3fd87c50fa216d42e885870b0200d46e5808d1abe1264081930119ce3654a188d888ffb17444348cd9194201048f4426d8f96208c1368cd919a6139c224426d8f8a1c142db85d10b0e161401a8dcb04da139c2768ecf1aaa4fcc6918e9e84db1f2c41185d1011a11243fe81071c1d023676c8c91020e3852000c90504de02342db85d10b0e1614000805100ca341420387c50f961c143e88803104610846af84b508923a647488e9f1ad209b277bc4f724653416000806500a202342c3858509ce13b42708ef70f8a1c142108d831a0a3a6277bcf7723d2366c6948d950076594c673400180024e0c1364d6989ee35a2136c08d0b0e16041368d2922ea1f1c3fd84970cba35ba6f1c133068e47da224c5830b02460a136c08d2dc619747bb87cf0ed6218c699408d8002174476c80411b963ddc3e287cf0fa21dac38285df1da63bdc04688631ab102362dd85b90b0e160c022813f005602642248eb7014e02c468e8de304da0a6c0464ef78b0e1614028806508423a8a6e5c4e12301000607b85b70b0e16142c091bd09da13846e58c9109321fe43fd87050f8e47a400084211b0634a49f98d949b9703dc2e885870b023bdc6e5840aa37b03dc2e887fca303103493a84b58b06161433b84b49def010476cc5df1b411ff62c3858109321ff42034cc1a92645c2412c043237a11d4053852d046e046406945598cee160c2c284bd096a04b409a84d9286634f2137c5df19823a1c2e8826f1cd210ec65d85590ed21d943ff88471db233fc4128493231218a46ec86bb059e3982412c5870b02209276cc5870b021f9c412ce8d09351f9e0828df68ab3177c7438d7d0ab209c467f45598bbe3a1c6be8c8b0b7616e42db85d10afe010c4318d3d0ab23a0425b8e7b09e604fc2d8922503d2077c286958d26bd12de2c185850cee137425b948b0969156602184fb03e605ccb46829b04d512de2c185810d7213742ac426f998235f44128e7b04de34f42728e4f096d09be66088251cf6177c7438d7d0ba21f9c65d80331dee33fc76c806f1b5e0a84137801b009219dc2c18585100612d426c84dd284a3a0277bc0330cee160c2c2810304e21d843b488030e4e12f400580bc9db300cc33b85d100925c0c99847e78cee177c7438d7d191616ec2dc85830afe1614a6d8065008a460467f8ef7005604b425e88050fce357c73784751db2457277bc065191616cc2bf94fd1ded5c0e2dd85b90b0616143e888031abe12f4737812d2e03029c0155181808a19dc2c18585007209c43b0876910061c9c25a84bd09b2002c0969181018120962ef8cc11d0e20946be4ef7ab1a3b6608c95e89d5302940154e8d8cba37da412c5b70ba216cc2c1858127e6142c69e942d086605ec01e8cbb003636bc91282a109b213bc4858e810ed21ae44128558998310f421b8e8d0b6e16cc2c185811d52328466080411b4a33349f9850b193210cc276917500361f2c912882309de460c6694da58b0616146d24ea98b0616147548d830082341474c8da589c219dc6d2886c9a0b01042db85b50ba23b64682885b1b6e1d6426c84e709da3a4474f8d691a853b662c185811db221b43e287cb0fa2208c6af8e912862460c74f4ed989ce13b474f96531a853aa62d994db285a142c7548d951db213b46a885fd29653b6602085b3285a142c032886d0f9e1f1c3b587fb1db2344cb4c8863053648846a84ed98086023c2c3858101ee126c32e8e089d5301942dd85b90ba2160c2bf858509c219dc25a870f1dee1f2c2079175241200b40208d2919ce0c646c480a708ea023c015811922b93a362ef85d10b66160c2c28ea31b423364a1680410a163b4c2708677081e369693a84b49abf161c2c18607088d337604e8448920b24142c28581186a145c6184905920a357cb808e8d007e10f421b8cdd1d5217a4a16850b1db2138c25b870f0f96103c2ee8da4ae03507466e843b1d525bfe2f085e922a6003c72d8432a263136493c4e5b8a2a49e225bc5830b0a04d425b4de78fa2207a482c9051d1a379c2094e39827e00aa6f3c90509fa3a32691c055084124166d2890519ba5bfcb808c918b0e16046f349059b4a161c2c08e19120a348c0828c911bcf3ddc6e5c7fd0931))))) (q (q (q (ReplayFast.packedGroup 6 0x15c2348d7b1bea049c72083db0ca6397c16a8e8480af536c37982330eea128402b96ad0bbe3a8202bceb50466536c3798775023633f44f18df5090239b407b84610832322c11783c707aa0f5c039829b1af6390401c8e1107ba378474284411d061f646eb860b10ce16943c0805700b21c9c3898717017606942274eb5a9b637d46f38e831d433a147088d7a9d070b4472f83db1c812e2611782a30bbe17a4a6d83fb0de608cc5c487750ce2046c67e8d7b00723a0c6f382650c2618e42e786b70cea3a2c2ed941512153a0e1eb83d116fd2e26117823304420f541eb83d108d2513c0938de7016a2d9c13c83471c41194e6fa83d707a2187c7088469289e194c73991631bce19745c44e1181ee118437982330eea39b408d8cfd00724592329c61f1bea0f541eb8469289e39cc8b18de70cba194c51f4de7845e0b946eb4de196d20d9c51c4dc38c86552a6cec36504ea41226abcae318ae155462943f587ea367268dc673226d097e12f809b0e05097612e965e99ab16342c7886887eb3354741926b07ea3a0c66acd1b1b6d0fd61fa941d19a9346e77184ed09c23bd46ab43f59a3600e412d858d0b16370c77185db07ea3ad464e8de10136379c48587610ed21f347088e8307e23a84206870309b2138409684d11da138462c5858f08ae11642da917887eb3b8c2ed8d1b07ea379e1558e1087eb02741fa8dc30072096c4858ef70ec23a0c3818de722b2355a77bc5dd1d4251ba6e1c58d0b1e014c02a8dc29d4316342c7843910d23a82719c5db232a593a6f3c135026638cc54a8ed09b9704d42728677097536d66da8fcf09c23f326dac4ed09c643622d2c09b04f736d42d385a504f60aea6dac90b1b561d842d58779057536ae8c2890a9923307c07a85f0991f155411f925c99135b548d996d898b3152c43e481980fa0652407c819101d312612680cf03fd306ea65921484af06ec12b4bcf80865c02577c21508f92a0629685cf08a214fa4d4c1bd0d660e4a4b3c5e928591b0eb1b8c26884f1944213847c8ba307840b9457f8a5a1bd212bc1b70055086e126911c84234f9c09240018b020004108858318c108561168510801b089c2a040018d860034108821504ae19241ff80010b0232246f3821a84af16142c0848108ee142c62d421584ae1b0c108800d000216042408c890afe0fec10a87750ba2089c4d489058d4e150210ac2110b0230d400686eb263e120436189050c92085426c82110afa5934a4d4257842a1364108851b001a259c240800104221b0c2c0857f07f6095c10882150d8612040068a8112ce1bac98f84d91b55259e2408001001a084410a86c309b216041ff851b0a16131c23b95bd0c9251744b388a309262692540c4d9120a36d423b84790dd64daa482c5390a761bac9b947fb8eb209c2390c1bd25e51b0e2c385810422312a12bc9810ba1085610a85150422324210dc4c728b908562c2858118b6084600685850a2e14643fd82150422313a10ac4810e42161462f421189021fec9b085190a2e00342c385850422086c10e821f0b3e095c29f853b0dd6134c3ba836115022bbc60d8bcf06ce21d2108c5170b0a29dc006851709021fec9b085a30d86000428c84110a860854108839907d51b0e2c28ae4842b000428c84110a86145c006858504220e84608421182ae1b84108820b042a1b6c2c292b30d861d3c3a18195186210f403c80811cde357c3f68d7d0ed657ca3fdc5170ff3160c2c28c588e43158caf3952a8ba311dc3ba850b084e089c29685408aff553423b452d8d561abc2e7426f8c921dd2006cc490a2e00042c0848104de5074935800d186a29ec03e8125140109be00083fd189216042968905090209bc39085d10b0e1604625858318c2114c4c08c490a5a0ff400089050afe120428584c90a6612fc2638c5328ba372c273847d1aaa323c68c821f01d6479c9af8cd28e43161c2c08c4b0b0631844c087210a16132425f84c718a61fe46e584e700923552390c5810ba3145462984e109ce3b3a137cc490a5a0ff4000890509023a043908cff0ba239ec13784b71d0d17462c385811896160c63089810a16132425f84c718a61fe46e585d08e43241429685810b06318477b8e810e423a1c35c8c690d4e1b32390c5870b02312c48282d11afa37dc9418dd90bb600e40828b9928aa4c3439083070ff6126a77bce810b02160c6308e610d7a31a476cc6a70da109be73d84dd096a200c42c8d7d04de176c26e86bd2c9d31262c0858518b6312429683fd0b0615fc2c2848112f2316461884510b465a3c11089fd0926317432496f12dd931262c385851891372e27684eb1d013656075847c991b142c6a148458bb2372a296c8450b061614644852d18b132262c2858118b514b629585250a5a21142a18001090215842b1856507fa161c2bf8585189225e46278c5f15ca29dc0ab8c8928ba11f411986f49913082c2c28683063e0cbcab18bf08a5b21142c185850b02316c62c852d0a4a211400089050afe15842cf841110d211d42f494fd285a08dc6458c8d006a3222434c5e908592116434884499bb02bc22e48698a2e21a2646c5d9191a322421e8dca90d314544348453120a33742958525192213b42708d951aa13a3607592149b2b16044c08c8d0afe365461a8045087a333266ec51719b9348e00a802702e5) (ReplayFast.packedGroup 6 0x47fa1bdd6ad0bbe15fca6d928326ee49f42f4942d22fe0ca475482e1076a0e64adf95cf063e54fc15b80730832145c50c8aa906f60c445829185158e302a582d283056e301c5688c2917ca4c743d587db2ac2110a563cac926022f7a1bdca1906f628645498c27190e2ff4580836b1cf10dee1bd8bff152e2c1461581a31cbe4a3a1bdcb3b15a6286c563928f0d3e0dea59dc6f90aaa165c41588370f4e1f0498e8a59251e2f9a554ca1916ba2d7c5548b63275215543d68833175a2cea980d3010cba586a5aecb5d230a2d1c5508b2526021974abc4b5d945e2cac5b08aa7263a068c3d68753256614545ae41e7802600440f381bea6634cc45a954338dea14c49f354258d8a1bd28a2c39f228915fe2bf8094a42348445bf830513d94f9eb7384d496172cc41848b0aa6c34d844e653bd954654cc5aa5395864e51f2993d32725e939fe07584a1024d15fe2bf93951cfd49c62aa823f24e14e5608f91c29cff39fc3c053738c360e141665149a742116a73fc57f0942536a2bfce4700ca0fec73f9373229219cc2f494db01d646c4308955127425a0c09382210afe117273fc0652d5a16d42ef80932aa239fc1d482e0a72714c428053738c925a029b5c60d0c1e1bd29b0cb3306122c329abd53313754d0e2d99474a663196491e8315139931f61df820095f32be46118c792a6631f298fc60d0c264a9a980c6f90aaa4512979d5a725cf4b9c56383a117fd4b9e1cd96a0a50f4ddcac99286a59f0c441878a02a47b27b491e8b329387270c1848ab4a52f069463151978d3205e48cb92e6a50f18b417d445581de115293ac255024d49769bb862c940f281c501440b8076102a754c26500ca0fec0218ea8a4ab00ec0829454a2f317148bc523d8626305a908c30f060627728fcc0c91a09479e17080a505b12986afb8a6088ab11543ba51bd855245a62ee9168a36703a417f51b181d619242508774a30b123ca96882f0fb646128cac6fd091e4a5a8c2c48f0885460e29295fca3030b1c3588396a2f30b0c8d1511d8c3214ac22e4fd188d217c27e6d489250611627b5c0ab08da116278ec2972436019c17e4ef7808a3ca26cfcd9f08d2454c0078011288210c277ac67727d93b8e23484309da317846d14eb58a4a1352750c28105fd3a2e1cd92b09d0b0d9c185966483b3068c1cf81d89d071924214847c9cff004402192ce9ce70d9c9a14e6d8bbe19c431c4e6789ce50fa72fd33d06f1390699593930e9538e698e81a32c361eb42408753024e02d49de4e21a7be0cd2708c5b70c711a5e88092108d271e9c2aa869f03464c741cf93e327ba46d49de86930d2e46c26fac677026a49520dbc1b7098614ea1c1c3830669082626d82089bcf0c7c19f441f8752107a104c5dd287d04460228e388217042c10481109bc30c449564dd7879a05dc3ab4af594f62bd45394c9f845e327c1528d6c94431bec0d2854f1441367606e96bc9af7091c18a80dd250e50ea69dc39b2562068c9ca4cfd8dba0df2672c29f05423cb265ccf1d2091324e18686410dfa5b5424a91f88c57175c3154c8b9df63f425c4d5fd27612c264a8894d005522fe45f88bb00552ab60cc89e384864d5a4ecc3bf1891275609b96fc93670c0c6ce47fb8bee17f42e74791aa4a08da3c0c78116662dfc1838c168f035a44b204713abfa0cea329c60b2b3518ae01c87fa8c1717242dd86388b4b0994b6443c787aa05fca8e836080b30ca41ae40578b4a015c7428d7b0bae01641e382791c42375c3048df51bce08bc720834704d61d843bc812b1d160aec00591f6878f016402b8f6a84f711a4a6d40599af637d402c8cfd04f6040465c85a5078e0f5c1e9944d1cda015c742822f2d321d843b687d101c24554733846129b509ee13d85a59bea08bc14e8d7a878f37d411783d507a20f1c181844184ea2eba1e3c3d707a6513473680571d0a016467e86071bea09ec18683c71af50f7601b81cf01810f1e2eb8d032d3109ee02c8cfd07ae0f4ca268e6d00ae3a146bd96990072575a02cc0571d0a0f5c1e9944d1cda181c05a82cf1cbe35ec5c180591bea08bc14e80571d0a175c1358765108e0f4c1e88d170c560c2c35f8e7f03e62b2c05dc39f17c101666fa822f1af60a741678e5f00ae3a142eb826b0eca211c1eb83d3289a39b430387910c55015e6fa80591bce0b4c67e805707320d0c6fa822f1af60a7401c82690ed21c9c1e983d71bce5134736809d017a37d41e983d71bce184c166801901ee04049c18cb880b337d41178d7b053a015c13983d307ae0f4402c8dd7289a184c1698e6d059a33f404e8019007209ec72083db16ea2c2413480bb28ee0ad213dc039045e0a741cc83d304420f5c1e88d3b247a073c1348aaf155a0e7405d8ab7062a18d455a40bb8eca1e343b48727062e0e6c05d4059845e0e641e983d507ae0adc16b80b504f238841b98ce516c9015e6fa822f1cbe0b446eb8de700ae32e402982a505aa33f464985a51af5015e6fa8e5f05a2379c6eb822f05aa33f46bd805700720a7473688670ef21d841344057a89e35ec01c89e3045e37d402c805b1cce015c72040599bae08bc6f3829d04f5015ea278de707aa0f5ca6d84691ce6015c02c83db1cbe0f1c08289d506ce26ca1e3c2d519f9016611783d507ae0f445b389d9068e041413c8e2080af2e24a6d82330442)) (q (ReplayFast.packedGroup 6 0x170430083df109e448c33393b72a3a090c46d8745004a171c15a8281059a1c5418589148e2b54b44188851255e198c1cc871491b74edca8e896911a65bbc32c82b504e60a0448e97052de2213442b87850f820bb495580d52b5e567a427c3df276e5474427836b134e17fc47e484f848a0fec1ff884f27620d1433383df224654741b58701112a23fcb8488eb11ce487c0bc95a712a6120c9bf89f111c220bc41580e90c9620443d387ef29ce56bc36e86e3119a119c1cd930e912b17fc4c3484f909e54741b388950bfe24ca427d3b707bd1ed61ef892f06ce25423aec2d106751d1624797068ccf005c00f809307be4edca8e824306ce01cc89185cb00520fec1ff85ff0566261c37f875d109e1ed419d8343066a05349d8836302ea06543a287430fba214441788d311b6166cb77866691a70fec1fe8481090a123cade898c8f6b4edca8e884f04860e641e083bf0f6a25044a2848f230a4abc20d830b12791ed61cc93b72a3a1bfc12185cb00521ed419a892f126a234419f848f0aaa068c0a692468f6b0e649db951d04860fe41fd83ff27620d7c28d831f066e14042a187b5135626748c2923908360c2c4c947b58dfe090c46987ad0f4e20cc3db886b07ca4f743da865d11b7090c2cd89992e0a4ef4949898c91a7551c9e382b711b6535491c830b119d213e37f824307f60ffc49b892512d25c1c9d8835f06c6166c4b2831f02ea20bc41587430f4e58e40a6834307320f041be869f12dd1d7600b801f012617fc4c3895d0a2e25ec28c83df2a5625cc0bc83df276e547437f807322460fbc1fc84850c7e106ca779293264e1b7434886950fb21f843ed87a70fde1d24427929b08ca58e4333865f041e0534af395d506861d741df837f127e055c4694cb98e0219042cd92892de122561b3836b11c922266728cb887bf22241ef95f72a3a0dac443807d11d50f7e44485b90b821804a49888907be492c00f8017011e0fec1ff836706d64eb447288eb1e664ec41b195a7045a4ea21efc889003e005c04791230b96171c1fd93bd29260f641e4836704860dac4a988e511ce5c2444388eb0b0e0374243841b02f201f46618d7b1ed223fc32596f71e66579c1ef8f59077e0f0446686b51206068c10c925b0f5a23f4334859d26f12226444949306ce24a400f8017011e558a444c889003e005c047829b112a0fe41ff8f391e623cfc78392050cee5a02456c5e5026a09723d1c81b25fa21ea3b1c7a30ec522562ff8894911322b4444807d121922b6b93801f002e023c4ae85ff115a2256afb8894915b01f42ff88a904e60644320912311220fe41fd83fd2b6e57dc240951d2de22154426885710661e143e0952d24fe0bb495588a5113a03541cc839d0b3a11fc45690718dd61b424b2c1ab0346259446a928f287a146a837c3f907f60ffc838906f09c241cab93c01f002e023c15a5151a2a2206a891d12306ce5c94494552b87f60ff4a955725864e5c8e1d4833aa24754741d283e8933f09ccac148d9933e15142a988d8933f236c2a6899ea2430fec1ff912109ce138488f512187f60ffc89084db224524f649e93bd121125061fd83ff12824ec4491571fac9a19cab5ed71f2d7a245a62cc507101e3162b90c3c10685141e2598506ae3f18fc321891eae3b59348d9571b87721b42b8cc24529d15c5e241848f132125fe1fd83fd2df9159e2b3897e90b32164b2745678ace523ab8ac24d019e59dab89c17929193a860748ea0ae230ea419383389327264c9de8920a6ff190c9bf570f860648e28dfc48f237d49de1899276a51f15a4947570d8e560422b71c0dd01b65b8ab85c4a30ce549261cf924892370fec1ff89072762246ab84c3fb07fe23e49d888e4ae0f0fec1fe8481091256f44af5705923a0c2c4d3559fab3e236ab81d0051f6a420ab80c4a5095e5bf6075847eade71bec95452f588364bd2b78c6ff0616199ab77c63f0c825b8e4c693bd1239534e244863f29a55b560a683389deb00e477a5417a82e517ab64c029003e009400b88bead7b19044c856a1847a06940eb533da67a4f1ab48c22b0de91e6602085dd1b021e62a1cc5dd2a251e6e2ec867913aa1e6c4309438ad03544c27093eaaccb25ec20d89729dcb1774772516d8df245b2b2fc65908c212b2b20c0330bae340c485553b8df254eaafcd64d254d57ce1879492abcf0e641ed83e92a39569e47c841b11e9560e193835ea447488c479427d8bca09f2ab1c281056924161fe83ff1209552e1fd83fd260154fe1fd83fd0c92127423b552b893e56f271cc39f1c7154962b1948eaa3b00a400f8025002e2c224a8d3b712a1540605a81d8a3db45448f6549da22a449c270912aa92757dc4a848fb91f6152447e548f87fa0ffca47548b8d3e49c2a3bc63f2c5d51d6193833aa8df0afc16b543d8aca4a3aa1dc39f27b94ef632a83fb07fa03d423f53ada75a0c3c1818888a75b221c18488e0a7530fec1fe864908fd4c063248476a2230fe41fd83ff2222443c26f8fdca51f06cc9bc527d84960e749d64ea98d521b42403c0f5100d397e193836097ff0d7c2f59574835b06b40b281fc97bf4ef45a84ac7a28e4dda334c39d0d3e19a22bfd50106850dee2bf8ac706f52d8e500830f18292d762ab8ae896774cf4a874b0582f64ddc2914ac7812a03a4b7796f32d992aa629a81bf078a) (q (ReplayFast.packedGroup 6 0xc549de8897095a023c21f41a992a216442e380790d2253941cc85cb0b724ef40d485c1118116e61cc8025061619642dc83fb07fa245cade897f01d65934b0389212d120e84ad788ce8b9700942c885c700f253941cc86910616196423096c90b8206a448684a5087d17062c885c7004a1bf403c80732bda4cea0d4c0790b22171ca728399004a19642dc85c10c02009432c85cb005216e415a81a905022efa34ac243252a5232348c02500f24ab44ae46678cee4faca8945678bb2103221fc567087d171e4ae8025091e124c46988a48acf01e41fc869508724392283c249092a4cba1dec6fd2e31077689a85c6804b2254012409180f20fe41fd90f709c2100a012c0250ace0ef433387870a0e007c2e0829703ba2234a498897002e007c048843f09020f3403c86e9275a22748ea80970b0e0afc06a82271122220c0bb82430336547c3a088a50e2e16740d5869083bb007c2e0829700f20fec90f924d276e5474181890d120e245c3fb891d0e02120c3bd81dc8f0f141c33383bd0ace007c01285c1052e005c3f887f30f6a007c2e0829707f6487c92687f70f0e24bc429892a8f0f21fc13a878690ff247448b88538906171a3c3c8530f0e2472429c079109f5a1c8d7478780f20fec1ff898d24fe1e1c3a1879f277e266428888c702ea090c0cd47f7803e005c2518093087d1fce03c83fb124a225c90f924d12be2434071864304ea0bb43c387850f3e1edc9df885312c6145c4b447f1aa3a007c00b93b70f6b02443a2c0791e59199e00b801f01ee02441de856700f257cc796443f80f20fe41fd8f47087e3d221dec567003e00942e0829711fe23941de888711d6199c24084872a9623d2333c8eb00f222c40bb938d04821d0c417866711fa145ca9f88f92b4e465a333c0790b224b24a8f8595120654742a191f1291e23ec46643bda49a23841fd921f11ea007c00b8093077a128c33343bd91d622c40bb83fb243e23d407186430b0e0f3403c88fd27560914241931325921d043a1951f11f2240c38b882f2a3a14541de819f0b2a23dc48288d88e2b190c98945c780f20f7a2b3c01f004a170414b85670a0e493438a85c700f20fe41fd90550872414a38ad3b72a3a007c2e08297249a23ac49289b31219171e4798081116609d445a45678ace22c42e388b88dd30ff49de91b12759159e2b3889700f623aa2b3c08100fa221a1efc7012d6500961ef80250a0f16e42e08600804b0f7ca4983fb07fe4ec4012856706c6492c9de85068b8f01fc4414567845a4ea41fd83ff2762141e918807907f6159c28388b1110e23acad385c68a0f01e41fd830f113e220c44e8507112d159e918807907f20fecad68f2d112e23ac03d88b8804b0f7ca4983fb07fe4ec400f801701261ba41b1924b0c964d8c28d802501d201e44b495af25b2235449b9533073625bca7085490acd00961fd921f07fe4ec403c8029003e009400b88f32cca22fc0408f488dd3005c00f809307f6487c1ff93b102ea08b4ab994e30902128c374924d25420d6c167833a8dd31ba445888f911ea23ac47088fd04861c049bf46e9802e007c04983c907b201e4ad78a190dd222e44af896312d2243446a870129ca53a407181c524b51ba603c83f907f656b40ee83030102547c48e45078102141a34ac07907f20fec870843d21e11a469bc88a08ccf01e41fd83fd1e923d2c2318f4c8b8f01f47a443dfa9260fec1ff93b10bfe232c33383df0b8e1a444c845c78b8e269ca49807907f60ff407595bd12fe56bc24086eb11be53941cd83992b0e2522348c5ff119625b4a4983fb07fe4ec44cd866707be171c4d3870104864dfcab1891e8b8f0fec1ff93b1133601e401483f9002e1464a95896d132e2644201841b13463d24870943d087a138c26d85c687bf266c0bc824300f20fec1fe83ff00e6066c4b68741101a0f7c4d385192a56264420d94e721e61b5c4d1903d0e4250f4a9292e687bf01e41fd83fd07be547a333c5ff003e005c454808f0bfe232c1fd83ff2762266c0bc949300f2199c4d38701261625b2333c8cb07f60ffc9d8807900520fe400b851912da265c201807d13463d1c7a4943d09c6136c21b85c782e63f4a283c41b1e9110fe21b8f4c880701e41fc83fb07fe43cc87384391e9d0fbe34c850687bf1204ade971683bb22c418188b280f301e4b6441a9ac3a4b640d3c1dd2c0d01e603c83df276e488a03cc89507be4edca8e824306ce1c54a9585170cce448c03c8937124a258c4af896502f218fcab1890d0616038c9da878905da09cc15a407987be199c38a85192246172c014807901d2558c19a87b480f319641ef93b72a3a0d9c38a952b0b1255b403c869b2dee24a203cc3df0e2a54ac4b983df0e2a54ac32c96bd004a448c2e382cd276e547437f824306ce0f24333851907de161c24287451236242443f891902f2106c427906f01aa4a6c3f887f70fde1fcc3ed8757109a1ba4949843f034e06a432f86910d2a01e403b84032bbd213e28c82550052005cad7812902e6167489091108e8b199c15a827307be1c54a9586592d7a4edc3a2951c8f6b00a400b95af25f11d16185848524fe1e1442696f08e2b0f7c89185cb0052213c38a83350f6a09143a2952d105a1d349db951d06ce248c19d833f07320f041df814d126a23440d18555275d1c5642786590b72) (ReplayFast.packedGroup 6 0x23a4b6383051331266e2e482632d8e24044ccce6d2391265e320802480db01b4a4f4993837a1acc1d495689323246c0fd498d8ce251ea4c5c0f30055261e109819a93070344064818492ff307c8ad85f088e718442f185e922a6003c008843108ba11cc29686f492fb040401995d72d5125ee02082ad233a50e24bbc135097525ce2fc825d0a5a06fa4b7c52d071a06fa4b6c6a70d9d0bbe32182ee92d32abc55c8acd1b862b3a4b2c25b1b91258e06e817900fa119cb8647f3878a08022f6c5ed0de90fbe3f983ee802f005cae84961802e4dea4afc01722f1044600b81108ff7005c3fd495d802e2f3a4a9c017150114b600b852c84af005c12b4951802e5b2a3cbc0170f2d252600b9344928b005ca654943802e5aba4a0c017279924fe00b92f6927b005cb76493b802e4bba49bc0172b750a2600b8288926b005ca8141af802e06ba499c0172b5124be00b95b4925b005cae3492b802e5172494c017294d249600b94a29247005c9ec40e7802e039a490c01727a5247e00b93b8923b005c8d6491b802e4d7a48cc01725d9245e00b918e8c8f005c3234915802e468a3eac0170fa921de00b88769223005c8ef490d802e4732484c017229d061600b8184920f005c8a1402b802e00aa2e7c0170b9d0d563dd87b70f3e1e9c1aa490582f2547a481c67d0a4e135a47fc2f305b523f633c93ec8e1b1c348fb48fb86fa0ed444948f988364c9a1f0c24307c123de1149690911b08fc44648f5847e54ea479c31522cd1ed637d87b48f33136c3cc48eb8c825bc21d8c3b12659239e1d08a2091cb0a7467248e1848a465246fc24b1911236e0208d7891b3091cb7a48d581ba4afa469d465193d23460798e82870705141c148cf8bb2399a466c2472db101660bf805891971274b7548c78e025a7a22ac64d08a923060008d4a917f000470248b9800239d245ac001199122ce0008ec4916300046dc48a9800238aa452c0011b1d228e0008d0e91430004763489f80023ab244ec0011d7d225e0008e94912b005c171834d24a122461cf9620911b1be49ae44c58b9a1312443c0392821220e11c92b2902b18fc40a45ef8bde497a43fc8891fea40141538f0690fb0efc1be4787869a1e1c184830d12ad1e1eaf2834c8e8b03ac3ba456b8ad63122305c49d2585141e37e85068b970d9ca7245bb8f6e1e143df83cf01b6091c43d85a586a20862255c6fb28be4ca444243eb80665aaa1cbc03b27fd0df6133833a86ef08741f543758c3e5ada1b9c6f90b350d3e05a8744869b2444131826529aa0d3448887870c1621fc255434d92220d341a7954f10fa0dd4245887f114d0d3e488834f2a9e22621a4c69f04960f342c081a3264a1554415929d0f4e1c5c1a4837c869f0d3c2dd891104c6099417c821f06e6470c474437384c603dc2e582b4869f0d34124891106ee0c549578911069e0ddc18a826704ca41ec1b9906286ef21fc4c2434f92220d341a7826704c609949f091d505f21bacac0894686eb1e1c131826523aa263a1a7c249062a4abc3c382650732169449d961705b202d430f9228869b182c4888787131621fc4d2863f0b0e099c13182652a9e4f8417c88a310fa1bac06a8227043e4e3c1cb892d12860d348e18954869b0f34133826304ca0c5437f824720f6418c826837506ee0d341a7923490ff098c13291d48b772444131826523aa16ec2e1829b0c0121f630589110f0e21fc43e88a290ff182c4888787092a12344c5487d8912226a429c24b09123c9a40ec63f101f090c1b58024901b106c8cb45a584ce09941c78391044e1bac2d247b5873a517a3c3c0f50caa1692305c91104c60994aa7937723aa0be43da880d0ade182c3c3959a901b087c9c547f78b76098c2e182b50c011ed6488826300464a1c488954f04c64ddc13291d505f2087c3da938a8fe7203c43e47b59222553c9f0826326ee099417c80d5271e146411386eb0a861ed23f8c69918b11ed61338265072e25c446b89391132249c2c381a304761ed428b89788f6b099c132839712720f2c4ba85cd004e140c0be92250eae150440e887d12f91e1e13294568ccb18fc24486648e8b187cacd435599fa0d52048c1bd01211ba61338265075a490a34bc23923b64f1a348c0170d2d119e20d87ef101a119c37194e68b97005400e808e8b8f45449e145c1802e306a2dcc5eb056648ba21fc50b02f50ffe075940887fb07cc1fdc0a725c10fe66218adb0a9e30fa12ec0170d5a1ac4b7641dd8bca09720d4c54d0aae154c642409184ce0994359839680f308f411d8892805348f49679330804b1bfc50b401f8bbe18e200bc1a91306007ca95897312ba00a400b943d003e54ac28b8025090a599428c807907f20fec1fe83ff21e243bc87990e10b3a457c87a40298a3225da00bc0290a32005c0b9807907f20ffc645401fa92606a4012865900f2007c00b83fb03ba0c5489a88a5112e4ef428b889d113e023c20d80911e91100e03e92a883bb0094a4986ff035201e40ee85c712d22294b7192a900fa231a0eed493004a01e400f83f9002e0ffc28b8519011e1d1404888b912c6258444b824302f23beca9796d8812301e41fc83fb080643dc33b81dd21c2407c01a809127d9077633b807907f210e421d90e5203a167401990e909ba4fb20d4d493035216442e380250cb2007c00b869103ba)))) (q (q (ReplayFast.packedGroup 6 0xd1c04e87068e1b136411583f1086a08c42c6858b0b1e13b42708d3919c6354c5408a95245a134413083610b8a04b401085b908be34bc6a4805b068e027438645c3845617041fa85890b1a146c26c84fb09de170c6a68d531ac213fc33b8ce30ddb00ec90945c38456100401f85c32c1a19dc728889b237a232a2e1c22b0802397444d91bd1b4d0af6115858f086a536c27f8d070076162425384a501ee19643388ea524120af43e78e930e5232746ed45a980c60acc963422b8456170478483f4845717041fa86ed0b12162c2c7873509fe2a3c25285a904560efc4f845a98e6a13fc6808a8f1a7e00dc74785c107ea16a42778e7d0b86217c39e949122e2398c0e089a08b871cd454785c107ea13fc2d484d915723a3c2e1868a9573162439a858f094a3a3c2e986711d112a3e2e08f6707e928868cc918c8e6b1cd47388e771442340421a8e471cd6118c11a82230b1e049c6fc810513f128865108e770b820fd42c482230b1e37e472291c32b0a0f6c5478e6294431bc43398e771d12288432e8df8944339dc2c784351c8e39ac39a92bd1ce11cd678d87351cee1bc411a85890446163c0938d1a941b09c401c940e933b16fc2db860089ff3c4c21ac5c107ea16242c68f050b820fd47b38435197a2b3466f85db141a17041fa85890b1a326c28d8ab909de333c33b868b10c21daca1c82a9195910d65668a0d0b820fd401982ad086a3bf426c84f909de33544ce85db27ee170c33b84391d3510d62c48ef9141a2b3415685c107ea136427d84f922d234fc747818f141a2b3415684d922d217041fa85db279e2884004805527ea10d466a84ff1a892b3665185c107ea2b347848d7f19aa36146d3843911965832566cca31a561e5466a91591b0a369c6bf88cb09c210e4b2a4ac38fa21c9c423917c957313b466f4a9181ee129a547c1f7134119ee33d8324950316342c58d348f2b17041fa8d970f2a34aa4d6ce65152a387a44dc58d0b16386c4d686790cee226a506ccb50b121634506851a944300cc1508f78942f176492b4a0d9cba17041fa84ef09f6394469c84f90cee391466a960d08723922115c5c107ea08ac27c84ef141a3a3a115c5c107ea1bb42c482230456162c8d54a0d9cc634fc6808e891ae239f24f8d5a10af126b66fc92131c3526ae54a8dd2934f170457d83f493472a5471d49a18b820fd42c4858b1eb5267666f8e8f08723aaa4ccc033055a38ca4c7c6790bb245d4a0c87ca93130d1c4ea4979855659024b8c7391d35258e2f58600928f33ac22f4939807e05849018408926300e49f648cb8cee19e44658d9691f7181c3048d8b193a35aa46ec58d0b16389c39c8eb091ab16342c58e350e723b52465ca951ae5226e44d8dec9157049c89b43eb87d62b7a447d175007e32fa445ce271c5a118c71248818b1a162c096813509a23b6a2e0c5c107820efc44045c18b82150c111822b11162a44440488b8dda1b422e0c5c1111e222a453c3671791226e39c8e0a913357145654893940a151c4ff488b8b12162c4458c6118d2152c629488f8a861bb41e186d09117222c2a8854518c9222e62b854718a122165478a78910316242c5887d907e31a4630854f15d120fe41f8aed0a8e2b9a41fc5490aaa31922e0c58b0b821e1e3c385532abd1e1e573854515c5194e1e181fc8b8719dc33c8e7d152a388a2e0c58915d216247918c528b7709044b145a58a564e4a255c5fb0c8e19cc2fa893a883b1be498543eb95862b221f0c41d141a0e74507437786ee0d821ddc3bf0b810d3e31a96010ce50c860c78df4857313c493c40798c8258a2000c00106fa0f044c4400180020d3444c830906fa0ed44cc400191320f8403c837d0732009c00e80230b86005400083bf076a0ea406988d7161224e4acd823b0d3e187c98c85430aaa155c4c089752502232a000c34d01b60df41cc8267004e00740118263002a22044c283bf076a0ea432086f711ae2c2449c823b25621a7c0d18d3b05721efc3db87c10e621e143d3887b278e0d3c2c28001114a25e440d83eb2a7a0c84493434f8d3e0d341e7826704c608641dd834e87c30f841be8023002a0efc06986712b350f8635b887d0b750eee2d2883e86a305dc1f0407980f222644b8848712b50d3eabe892680f312ac011807906a2009c00e8015069e2c2203cc07909560df41dd86590b775784329407980f216ec46b435180f221f44424079869a12ac32c864111aa237444d888f133622ac37b88a70f0e068c1a680e30b0e0df41cc826704c601e444983e50f7e1edc9da878527c605d4176835106ba222a1a7c34d01b60c34320837d07320d3a46ec99d004e0074011801516120df42558399069a0c3406d8641069f5b141a792de91ab0ea41be48a787b223ea2ddc3c506f912ae1be887d11aa263c4cd84ab076a1e1a255c9ad11ba0df44d189a10122251c34f81a309560ed44ab44ab914e237411d834d0c86161c1be8399079e099c13186fb09561efc3db93b5107605d42dd835d1261268e45388dd04760df41cc869d0a9e26744ab88e7069e4c624cdc3c106f9235643e8023002a235431a80d32b35235646a88989333009c00e8023002a2c2246ac87d11aa007400a808f2aed2356af0899d06fa0e641a6959b13320c244cd84ab0f7e1cc44b8895b11aa23ba4cec3b506f926661a685c904c6) (ReplayFast.packedGroup 6 0x327e93294f6993b184c2e74c9b80420622644c261067d1b1e363823698cb4ddc2534c5986fa314648686ce98933bac7cc84391f35306e110823302512f4e139822f08461bd42e74bcf8af215f42969308977f0d9c5e54b0986ce2f7257dc273045e08d4484845e95e30a5c4a4890904692b3e113821f03f92b360f781e504692ae62118340952b062411a4a9187ae0bcc2f58322951f0ccc2e74a818a1e10ba525c6710249285ea868924941b108c19d432d865a00aa4f8c13d005527be35c86bf213127560e889d50ed127aeb26832293b708841198126931f123c4c745398a5a14e24eac0370e7a1c9ca6149ad8c0e27ba4d5c515134f05040c449a3aaae0d7a4d0d42904d126461859628931f120c5e9498d8dde14fa4b8d01f20aa0a7484245a78bb652fa103c2070b4e25c24b9c5d70bb63fca103c1050072081c4a84971820a02746528950925b099c4968907028208d24a8c03928090816303820492730c441838b8a923b408c844829d20b1246e04b968b05fd097ea2a825f0e3d244615182a91ff523ee4ed89eb0606272a392c0370e4a000a00ec01b003a00642f9897291bb12142418c8691ab121457845358a6a23da427d68707cd09d61b28275109d0e361c682cc91970f4c12e8236915b298c5258a2f136628f2455c09d1419226e32494f28fb71f6c38c488b887a0aac7da42118096178c10848818942458a438c48f263512b607780e50959217e1228081230920a62f494fc904b1214233940a874b3654b5f400d88a21abc006847e86ef0c9c1d2837685974e24438927283730b2c0dc93208fab177cb5647c98bba549a3d4c06b00ce08d23cac4f70ef91e462ec92608ebf077c11a473f8e7e1d7c7f784e71fbd1d7e26d84dd1fc91cfe7f08ff08e731a7c1cf8c8e8e6b037431f92768e230474204470d90ee007a0eec2f32b6101b60ee806c8bdb07742f6470783ba2642239c1dd08e51bd60ee936a8de30774a19468f83ba4f9a2e1c1dd284917060ee87908b1f077471043c783ba0f1a2c6c1dd1049162e0ee8fec8b130774b72452383ba563227fc1dd2dcd117e0ee913288b30774948443583ba5bda218c1dd2961108e0ee93de881b07749cd440983ba24720a1c1dd0285101e0ee891a880b077492242f783ba0bda1fac1dd24550fc60ee87d48647077448842bd83ba45ca136c1dd235109860ee915c846f077437a423583ba08da118c1dd2dce5372115c1dd00da10c2111c65d12f1001600580050179070e01c80371f5d04c609881c302c1077611181dd151e34aa0eec58f086a088c11894db0456077401d85dd151e351421b826c846316242c68eff0b8608c411582350bb2369a11ac1dd045610d42c794db046a10dc6c242358b1e10d4a6d8f1b0086088c0ee822b0de208d42dc85a9068a36146c58d2b0f2a101c23187c502561f444ea94471ae635ac09e80a512a108d62c7843529b6359c6c28f1b03ba08ac6c5840723223c62118cdb70455088e115803f046a138c11882bd08121f3c3b58f1b088a088c1308d2504e2369a15ec2230b1e10d4a6d823103ba3aec7558463185908d6191822b007e08c415e91e90f8a088c75d8edb046a268a191c22b007e08c40ee82bd23d21f3c3948223088a3c6c6f48d2524aa386a15ec22304c2088c118822b1db62a5471d82350f8a3ddc6d3423582660774111858f086a536c755846304621c1409587d11e320af46e6823506450af62d785ad07e908d61a285b8844708d4111822b0bb208c401f84ed081a1f3c3b587c5057a101442d8d72857b1f44382858f086a536c11881dd0b1a162c133831f0e72235474d87110bbe23742118f19057a36f430985b90bd60cac2e7422384561764118803f09da10343e287d10b1e10d4a6d858d0b16088c11a83f1080a108c78d875e88470774240858d0b162374a23888b08c625c2202c22b046219e4b0643f1844608ac2ec8231007e13b420687cb10821f3c39f87c5025617041f88679142e04cc41483250d1a08e49b843f1845608c41f8868e87eb112c003842287e308d4111822b046213b42e083f50d7626b44d381c103ee1ea449c4235845608c433b960c844708c4111861f03ba12043788673186d088e05a81dd090208d42c482230b1e196445542bd93563772130c58b0b1e3b9c3888eba846308ac0ee84350b1a162c2c784370a463aac2ec84ed22ea263c3e58e2510821ce46688e9a83bb2a3c11585c107ea07746a6803f1d9613b477e84ef1d8219dc9f68d9083bb10d42c7822b07e21bc411a858b09fe2a3c11882bd080a09840ee8eb91a3e356c7738c9d007617646f282fd19ea115c04d85a91daa180c6e386771159077611582311b6e23ec115823109fe2a3c2c782bd080a09840ee92090f92211c2ea85c107ea51fc31341dd845617541f884350de208d42c5858f1a4a338c3d48d0b007e327467782fd19ea116430485a91a2a0264676867703b9098627f845f04c2170e1158db719d1098611594f504c1117e27f822b1a3e356c773826126ce45d2202c5c107ea163c4c642618456027401d85890b1e2a4405e4231886a2a3c2e184ff0b1e1634291822b080a08c475584ed1a8908c626c822b08020fc421a82310b1a162c2c7870d1cba44246928d611c36220454a922d09a238ec1b085c5004209842dc845f1b9a3aec2f2805b0546)) (q (ReplayFast.packedGroup 6 0x9d41f592a12e2a0adc25091a5163a1c566718b54894329ec52a8a7f2c36284a1f5d21b04ea008c09284a12b3a343c11b86712b36232ca7193b71cda0fac16e861b127a0b3400c921d2cde162438a43eba76e008c092921b0ce217e425085f32b3a343c11b959b128a09d429683991b7214543c3966f234a22b452f970f147509d62fc8023024a12842f9959d1a1e08dc338959b0a5a232c24094e3276e2f3c950924d2dc25c5413a82b72dbe24f400786750b12454c28d83eb09b2312487b893129d92f3e90d85f90046049425085f32b3a343c11b88350ce2566c29688cb09024edc4a2852f17be2f3c28a87871cbb3d4484682a520b509d616192a0804709d401182e09b8f371c5164e33a80a4cdc8c64db9890659ba38ad1a50e2925c652f8365148d120e8d287151cd909d6011848304e91c5653b88ad14e6291c38a8a3a89074edc2dc924d110259bc16d8483276e16e4926866f12e259bc6c7c22f053e0a8c6b648ef86d60d945244275a83a008c16d85b9249a4edc47784a10cde16e4736839904ea25c45e1cdb9045d25c611b93a126e523be9db82db0b724934736839911de46c41d4944c923b16e49db888111df536c13a80919222247421b89708047008c33889db2ade19ac2dc924d276e17cc47791b129b60244241c9112b0a39b41b28bc909062f0a477c5f30ce2276c319862f1c660af213acb51169254a459940238ce219ac2dc85f3004609d49db8bde84eb52f44ed956f249a4edc1268e8d0456024673688ef1b1e162449d40238ce219ac31785b900e64edc4888e5d1196008c1a6809108ba46c4ac28981124e0c0c13a4e5d8b7219c44ed924d276e16e4a0e891d0ce22444335968d0b1e0cfca598971086e39b248ec91d21052cee1be80e687f32a845a383a116610fae6008b3b07f20faa5e7ce5d179d39b64d98c00976f155461c4a9d9cda2a7252dcbb714cd28761b58a1d14b52c865908a329ce318d4b8f4e6dad460e841cd8b2e953b2aac54e8a9e9acf06d448c4c079c9233b49994bcf9ace30d2297cbcf0a5e23da5f5c87518d12cee6218adb180e2cec5f54935926a398a5f5cadb263a2faa735c6d512da15d2525c2d51495329e00e8cf4992f08bc02b8319192e177448594970eca32a4653878d290534aead880192b112a3e05a8d2a87270b1c54783928a5f14bc2bc49298de624a25f6d03f1dca44521f5d29d07d60e841cd8bec9cbb3974a728dc29ccf022c483818502861442732c24514bd06de2a1883f036e3912731c0ad059935166a28f3b209e0a848094e5dab82370a728d11b19a2445c39f4e458b2239126e1cbaf16fe30446008dc318193926a5d857880e3061428580709c8f050c3474e459c8a355a50ec39b143939162a8855315d938eea548a5e928b56bc1df89449c6b1914a154e33a7425a0c296845c9c5b593421a4e2b863e4f1a713d21d29b64b72712c5a92a2a259a711c32b0c8d388608f8117046922361cf888c9c3f22248028f0b054a3fda472c64b2ce5222644488e505560aa478f4db99bde0a746bb491da03a0a748294911923a24446dc40cb8f520a52062c0c5019600aa6a2cd451e420a7478b4e1ba13e36dc80745278a4e15ca705d083086e4212702c3a129c9369e1be894487ff39fc90f8da707fd37e611e83e69beb250c3674ded82ca05ac0154de982f2066c23387409bcb13b427291069bbb10ec8184ddb9ff23d1a6e9c32f0b9d3736022968d02e537265a38b430aaa2a824c6c229131933761ea8909005608d40a2835c9937326c11a425784ae337256cc55515b12ede59e8369176d2c765178b3906ce2c726e3cb3706ce2c6a6dec26102e52a562028a948f0f1e1c6308c530a9a2ba23ccd083210e423483b908b0f324012494c9370056050c4944bdf97be2cca4d9cb8d167e26cc5dc4db9a01e413414f908895ff00cc9e545458a8a2bfa190c0310641369e03295509b2f0f542e784232ae936465b0962d1679363e58b8b5116922c3438a8b4c9b172d44b168b32950301b454082349b0b25b42be4d7f986a30e456a8555186a4a7c6004a1d87c228726bdc071129135e6783843d201135ce2f895b69ae33c1c8058439201135ae33f833a9acf2f2462d8b991b86312a1fcc83f07f135862eb96589a73046469c4d5b884624f26a9cef3087a3bcc21d91131fba13948874d4d937601f45504d4b859e0bea447c4ed111d35265f182b49a8b0aac1528ffc9a7f183c11b4d39822609844834d358bb21774aea90469a5f029c23f4d2ba4d62e0a5f1c5eb08bd25a64b49303260a06945f1471b831e1c6a692c2f30569347e0888b830285332635686b10ff509b61e9823704da332268dc1690055079e1c3852f03cd34561ad833e8f2f03143cb4c9b8032326a687c22104660482685c83f2d39341e03684329a0333d429181be99fb09340fd43f587ea117a364c6c9046d33d608e8115046933be033829699db15f42bc84ef0e4133ae59894e5168533a69d8851a938b27144d84ce58c960f5c11b4ce39546586c59349c586ce2712590c3671641337e1fa829699ab13a439f4cd18e7e13b488d4ccf8c1e332635685ce89c7138c2768faa998713fc65fc1432449308e7be8f8109c23dfa5ebcc2315120d9c5eb4cbd89be446265acfd72206139487f4cad8a5a095c29f4ca58c3208da651c5150b81) (q (ReplayFast.packedGroup 6 0x3ca41514e71ac762cfa736c3b505c12d1657a8b5906d62d12723cc0f1c6b2d2c1888c549c4f08dc8d993729c3b29f452f831114512b7e2a9855115bd384601c803d1ef9382e26c96790b26167428d85770a1a14a47104dc780ca5a5246ad67911aa164a6dcc47f135352244d4944c956b2ad45694d8f88fa356e37586831255351680a965d214914e6b188c348983130429c4b35808a0d0a58cca2b16320d9c59a493f927e2cf2671c55514292ec6511839d1465298659f8c01062230da49fc30b162123be6e388ef17620da45304903a1223efc27690828f632c345998b53145224fc58b409399c60114481833b1e52024c03083632d1a4e8454a82d70f62177c30094f30b7e0cd41c5823699c70d0c481ca950bbe2cc430048d5a85e17b4285890281bf037c56d88d51601332eb1996248ddb319c1888c14844308847c190170dda4022110d65d1f1a24c485341f9844207e2653cb9318aa303c5e2893f14e9325e495847c8edf1dbc8254c4980b636aa60dd0071f6a424a5efd31f254e593431c4bcfa722248a5e1c1110d052d6e309801e956b5a9c1818ab496af5a9c1838aae968730ac4468be6966f401cb2e9092966316cc2de94729637155454b4aa9a10659748024aa58b8a384254ac01d01292516433915728351c4608a87108643139419045bb890e16ea1c3c387128924fe121893e82c70aac0b14a178cd6285a386c60f0e1904c601b81308dd3175c3c746918dd21a424b0d3e112c1257e2da895e951f1bfcb5c49219336248248ac99b1229292e6c78bc2837308fc8fe400d8c9a0032076c0ed0371287602093ba9337553c00049718a4a13d42da845d004216dc26a49698476505a4a2c147155124fe3208e8482c700cc0b1491f803a53e2429c63f10a51e8e18487a2875b0eb47544313862657ea47dc39f2709238eab3891e901b3efc84190052d36424238ad07516a111065bf84411665076e9089360836b06d40ed45c7a0960a7c80444a38922171a1ffce0b21110c1647d8305061e2df2108c33f07060d0a02ec0112431008e38a8b50803b00742518e71003a4f5425185190be617e4011805d1496306c092837d057a033c296857a80bb008c00e84a3042217e42f985190bfe4f54b41968d00ba02d4067955b0af62e0c29682bc80bb008c2ff801d04aa4e84b41968d094617cc335821111c6276ca5e8407067d008e00e85ff04aa0ffc2fc85f30a324f54251970b2d621914011959d26b6033c8e3857b0a82555cb29833e80470074b8586f3094609542ff83ff1c4e4d8c2f992690a32145c9ea8073283a5a3401180cf019a044caad857b234e2a5429483ed127e01746458b3716b62d5c5168b1b154a2d0411e880c927f0fb4474c8e92cdd008e00e85ff2e164e8401148e9a34a25c2471c01d0946099c49d842304f202d44ed4023a6c638d200ec0230bfe007433888e9030655ccaa8956e803b008c00e88e3019a031c44048e3804623a40bf821d044a238c33784350bfe0f54acd94e32742101c16d82e126e6345492648e9804600741b048e3804600742ff85f3233655d2457cc190aaa2b2a440c3610a5f559c484401d80460f5413388810a5e033c06680c7022a04744848235028a2464337801d046d14be440852f00460f5413385f30cde17e411b84230b9e229e30d82da910314bc13380230ce617e4711483fa10636dc80248359e9a0aac811438185b60e04170453f8c5a0b6a297c02307aa18bc241c2670cd6356a1f5c66b0bd6365a1c9d02322d24392153c03919950a8eab3893e804717fc0114275982a229c53d426d86ce2f52011c0231336008c118c9432b4108ae80d908105563d120edc37d07260e52048c145046901760488e6c8047008c06785f300ba0f5c950864b249a0b4c33996df29fe329c672405d804649ac06680c7019e02d49db827511020fac29f84810cde047408a805d045617cc2fc837d04da2a740ed8237045e09e470e8347162d08ae02e80230a7e045408e866f09022cc41f582751102033406380cf276e03dc1cc82cf24d617e42f980b50906076e377822b054620d43778b1d14322914136852f0a5a0a9c41f82310a3625a42ca8501105a05343a681db179d120e58e926b016a196411b8b55151e325c0a6950b16862a7a151c8e311d20d9c457405d804614fc3378b3107d609d4440921b0bf217cc06793b70546017411b43e186d60f8450e42a78a2a0614723851080bb20d402e8267067e348c28a848280bb14b42978d45234a0172151c22f054e0a8c654422b8be64874115801d11ed14fe59883eb04ea220401180c7019e4edc32c96b10ce64d6cac989451c9214fc5a8883f148a551481f90b7225244947b8860712f1251613a888107d6486c4a24b318046486c13a888107d64edc598966e979f28245a1c36715352cc608d8945a76e2444ac2836b2a910fae1f5921b0046033c9db8e1f17bd24a66e48b43253a2cc21f5c023018e09d408d86730c8a1bcc08981190bf203341f5837d05b224a4166840507120cea48ec937067d0fae011839904ea046c90d926b276e247473642758bf217cc011862f0cd60b54338837d0b9e09d460d8a0c84eb4edc0118275023219c490d83ff2cde24448d2954884eb008c338921b24d6033c9db955100ca39b40488bde8047008c09286712b361204ace93b71196) (ReplayFast.packedGroup 6 0x2722477c2591cc60b3400c80a911dd229e00e80010846229c49e48f5a106424484584e11db506e62fc801d000217cc322866f0bfe08dc296832311961204afb80b5037214d438a8399077e352c43f8b1d11ea2a7c54c89bb061258b2494d099212e1ae484a41b9abee191405a85f9003a00042f9866f0bfe08dc29683231196120438a8399077e286443f8ee719d624a419f814d03722ca45048a9f154e1c049e44b299652074a0dcc74f0e9a1d0c4169615037124a600e8d370b1d1c56322801d000219bc11b88cb1a5d1916afb85ff0c8a1c544748ef891df328c68248ad803a076a38ac62f05aa120c19d4645abee17fc32288e9003a17fc8b1919b069e0b841cc83bf1c3e1c52322c01d000217fc2f995f72d6219cc8b185f90c8e466c322834f19ae0efcaff839910fe1c540ed8a452b6e23bc00794a08e2b1c547a689d1125201f44564cd799ae516252dc1db14b523be52295b729fa5284ac595ab2b1e01c428a868311de58cc2c94cd7865e5c8a65bccb719b61aec66b4d2f9ad62c2a050c0a11a5d3bee7da8f829dd700744e642a59dd60a947c34ef99d2a007470f89cc8b7302c42dc4ef383e64b824e8c9c929ca2742773c9c913a24d5c4e94edba1063cb48478fd5210d296e8418f2d14b6422213bc03b04ed3b56055845c9d97114c0154a2f89f615f2261c4c3295506e65198a09037228ba47acb2911e90e4627d8342865b48ec19683908adb15b436a4ec781a2032415149cb803a000448695a0860b0c144e54ec580fa287a5f7cae3181e0e6c5f74d038bae340c8c54ec189fe133a75fc64b179d3aee163960496170ceca35834293972c2c4e54a1f944a0c2450f4eb982ca0fc275ac2a9055e3c52515c06f054526c68439057054a3d2a456c8ad144a26c45158a1f09160c248444e8d9ea64174152908e94b710f4b6e4763abb221a22e3c01b1d190dbe1b78763121514d652d85c70a693ac630d86b49d5b00742534eab88fe129a754c5e91a0d3a96783934b1e613a6e23e80f3258d22268078f37055a422243fc87f1c3e22247814e95a41e586484443018caa03d41804e938bd63c72708ce1121053a3e9d3929e9d1b00640df87a89d1355d490d4e8381220cd273ec2612ab5387612192169a3705c468d4dcd8f524b1a5fcc0811e592e063209536963f1904b1745d189f6174223bc92b08ed15160d485510a892c663208b80960b30e460083a115a92ace27d968e943b2fe460c839b15d92446b218c348423084421949059c3a15ea437c9ed091a30322f6c6f5003d1226244947687ff190431f8ab2874b21bc8c54211a40217b2049c09504220f5c1e8801d0f02024caa88065012a046c02182110de60e941ea83d1003a380c5258def148a2c7c2428b188423084404980950232554420281df1b9a13f404a93b707fe084404980950232554420281df1b9a018402180650236007479480730a2a0d8c28c8b05122223a448243ff8422024c04a81192aa210140ef8dcd09b20184021806502360074794968d238614541b1899d143a23a41ff4a1d948a420c8029049210a42248488a1d00821f1490987050cee3c6484590870a66135a108c093012a0464aa88405003a267404980431e5255440308210920b2c1448241ed86fa07c469141e383da078c11a4e7587aa02449c04e51a4a6034a705c279012128c65188e0b147e0c0c5324141805602460a080909c3b14b411b4e11a2d24012705c3112c8d0c5e3c6831699fb06cc2b48cfc99bf52d42e28eb4997b117430ac61519492d5e59f8b53091e2d42590c48f185d2c163c093970a712b1e29284d08a7344e429c4ab5849a4e72482ce1d16a22ccc4828b4c952b10d466f4a61ab62389a527c3230d8e0df24d4c9b714fa125453d48d587aa1bd2108c363042122ae591830b160d21be0208e10907f39dc00f47738dbe4c623b7c4692882531a2e3c36b06ca293a2dcd28713510e1e563939683cf2ad45ab83112d4d061eb2685c28127024c9db80948127507454a8e77030e4e8404a8093285603a40f391b326ee0be4a79964d056e0afc2db95cf012a2a545308387023e1294a3d85170a32598c6e6876e870f49d489c89110045079e54a8093030e4e8473b942b07ae025403185b91e5217ac47f9221086a180495383430afe0cfc1cc83c1077e0c7c1ad85c71c420e1c0f385010edf391c39fce511f661cfc3b984eb1979171e04a92a7056e03a41bd80f7152a49d49cb8a611c3a452489c80230b8e3a0c1b58c152b4a2f822e3d0231f3a43ec45590f88a6b2c8452d4187a83a061a1c4c38904ff21bc19a4187907e23a49d08093152a39dca1583d705c6481417083a92b7e0b6cae7883f2d1a02541a28e75005a011419f88d51c1614d40c3835b160a09fc84d90090b8e1dba13fcdb7081e3fd480587c500b617943b6827e968b303c1b58a748a6b01141b18e212cae06fc11b853503ce140473e48d59cea011404a93a101262a5473b942b01d20f5c16d883f2ade49d41b19657152a39dc04a80f72d1a23546ca8b45229242e47c8900f115642c246ac96711aa145473eca751cfa2d2a742d61b164520fe04990831f1600ec84785d5012a03dc41f900509b2462c3b48727000607046e68fbf09da4242741cb5314fa0dac60b4e7f964e2ccc1ce8b549cfb0dac6074e778b7a16d43004e75a742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be057853711ed0e360718824815b02b447b861b07192e7e5cf8c209e3b00742524b89971245fa69acd35207136ce6d9916a9e37098c037802a9e2b155455f4a4f8cae293a29bc53708b928961be8a249e2703c46324f0f81220ce2781d5a30fe21ae46cc4b5fa0063fec172900e810700d420791d701052c3e587929f166514ce16280b11ca9051e0a38532928f007478781248a6702bc2998946961f2a9c5878b391e062d7a788c48517a13c3eac881209e132464a714f05846a02441c44f038c8220e277fc2c705b13bee14093769de73bec7c64eb589ce136c8604c6da50a33bc17d4a07940e510a4d7c9af141d281ea228a06911316042c2858718d920d64448eb510693aee2aa8a04836b00840da82cc9cc7297c53e8315136d0426120810899b7471c66d4d41852659cc90082369937350458540a9859a398c0548c9a9127224c5004dada17a13848624d1fa3f23bca64bc0ab192d021e38e8009010d25be132896e854b0a948194a0d9ac636b22e8c13b0ba10e260568388834f00740d3456b836615aa2a2ca0d0a861512680c6fd237d130e2b484c28d631ac475d4ab5819e2ad24afc99b12bd27c613389f0993b099464e49a5800200744d24957800200744ab48c9800200744644985800200744c246938df21a4a66ac0271a3d209631f882495e3098c5784071801e01c2668c11d1a012a461318a9095f7098c57d4bd384ce2f4a4b7c0ad12dd0d261cd834886a30d9c1a84a0d880233422a2c40119a912e625c85451419268601c89a09dfb05b40b3802a9db357ac4f645638ac63b6277cc2812a2935ee89e91411af607fa77ac5bf2ae9279618689e487e309cc11783f09ddf40fc8958fa91dea449a50fca1f1ee53b9e7aa8f4709c23d3a437c86f182d1fce2f182030fe53b6e11986f30ee919463ba84790ca210ca762ca0518320c546354ebd8a32104275cc2f3258d3ac618a95f48523451c40382909d5703bc4958774921b2434b054e95a17a3f1c27290c49d1b0c545654d078506341a72ec2831245396683896069cab572423f4e4d80265442722c9f318020c5461b4c498072312271ec0ef08f935fe02d8d7e9c3f404c77290a29bbb427c772900e8cf319e46edd41504d525ae077895d08f1252e1a6896b0616252a6d6c0011a6e25726ccd0af2da23cfa6bfc2e51b552ec65d88c149ad700cc0414ba3922a36b24efcba313bd2456941891481e35b3407880f5085d245648a85f10b66541a6a5c115274934867da900e9a234974a264d0785e6248a675c915183d336e31682d699af167439f4cc7862a303a65bc2552ced32c685090a709ba428a651d377236612a2348c691076131969419489100d308e01a803f1ddd2f065a28498828309cc117826505e20a0c1608140965b0324068802a915709cc1178eb88607079c1cd88ab165a0c0c5bd48ab862222aa5d8cb990616319a5d2d0171f6a429a48ad2830be22454b6082f88fe715c43f9498ba0263ed48514291983e0a44b39806708fd03be077898a96bb526c89d8c36968b07ac0f0823496530f540c34b058bb650548c54b039a2213846904afd80ae2a6676484e11d79290e1be8637144b243436849d1944a27445214a6b89fe489a52dcaa30aae2d52521d035207528968229041206d287e7ba8f6109ba3d924faca6b168201ec4fa4a0d9606152c57e4499801e12624e8c4e709b6410a4e4cb051afd26c660a967515d123d630c91c6867b274419e44e39846138c7d18fa691df27342488b5091a739145ae8c68914f0064a1547f1a1463cec21c90aa8f07508435995fc8b7b067433945bb8aa61e0a152c2a51bba3c3a152c437087a3c4213bc4331a0e00640df41b9885a10bc2de8d9880b30ad40dc83ed04ee0a940dc805907da09dc317848306be23a213bc1b900b2177c3358671003a00042f985bb1d2a09dc9aa862f1196120c11b835f0a2e14642968a0513f6279c4f089fd0fe227fa2ddc5f3037201641f6866b003a000449d82d505a647540ed8def141909de74a88d3139901660dc801d11de17fc28b851904ee23d424e866f0b3a23a41ea835f086a229c2698059016a3b1caad873f168a16ea47ac2770bfe17e4477801d000219cc323955911d10a961ea88e884ef17fc0dc85190a2e17cc2fc801d000219644e48481093a19bc2ce8869143e28944698ddb1d1a397411b852d2d763b044d888f512b2181c13b82a4944b16ec59f8b4d139a28a45a495ad01f6090403e8de8943f007405a887f0b772cfc5a689cd145216ec5a449c991de17fc8cd89c893a3134c64549c9803a296a4e2c9f318020c245c648ef87da06e238acc19179a0d9c53f4645981629c41b38bc087170e2c1b5836917490e2e528836514850c161c58eb0837306e41b1822d07aa17cc10e82252a2a341c1af85f9003a0004195893d0c8e235430a8eab0ce506e62ff801d0372015c3228399060a0f44474430591a60f5c1e88def19620c1421e8ec513a1191646983d707a217fc00e8645148a2c744e284910e2a19c47018ec5198d1c5637783d307ae0f443678535196e01f450f8a25176237c2322c8d30dde0f5c1e8801d1bde32c472c8e3d060a10f4ad08e4d0ce2395435d89d300fa28ca0dcd5f70c8a19bc338823703721c541df88a7003a00043378237119619c463282db067e186c47749c5938a) (ReplayFast.packedGroup 6 0xd261b3824317a22dbc31f899084d706bc135834908aa0b5c26583672a6e20543208b6c89970e64125898d07520f041dd83ff25b6132c52043ff87fe264450544cba5b649c434f8a3488ab22dc22a82d707320ea41e083bb14a2283ca458a6688ab54dc40a8b18869300741a4895707760b5c1d483c116862b4a1a4c2d7077e00741d483c106922c2454b4349803a0d245d5888d15810d2600e8367147e29645418a1b01c60d22135c1af003a0b5c1cc83bf07822864322950504d6300c564855529a509ae135836714724b6c508426b96d24b6c55d41af803a2bd45ac8367035e263c5dd41af803a2bd41b381ae83db0624049811313b617f42fb801d04ca32744f58aa4835f58dc7888bbc8313024c15980e7004e044cab78363276e0b6c13a809301ce536cab7801d0a720994159836313b617f49db85f700e627ac46381890dd6186c29691b30ff60c142c4833f0a822f1c0a68c9e8313024c2fb826513b60074044808b046e185c3fd86572c4600ac9ed8331178504661918d3f003d044e0d780270126039c1598113018e09aa089cf1f0126022caf781130232024c04580b508aa39f426c829b03da145408981191cfa1364049808904c20624133891883db481485d900f213e199c85a41898232044c13080930112102414d835f0312148c69c834d16be07b482f445580ae0c6413c8ec91c520104af78afd11f909ae08c8113016a2e0c496833e83db176c135876710821a2c9f2867721a506be0899214824f0df41a1833b027a241a013c127016a024c0448027035e1bcc76d8b831b2a25740f6851512cd06be049808b01ce4edc0938027056617dc0d7835f02325464044802b0b9a03ac14d801d242a54e4aad84d908aa252cb1e84c586fa0e644c089271176172c4a64455929a249c45d825786ce162a0d7c119016a099c13c9519120d009e0938119016a03ac705809301d602240938119004202d466a808b0bfa009c22a8d9512ce061428a874504ae06bc0b2814a84af024c04480eb0232008401380b519aa039c12b86ef00ae2e0c34187fb08a23dbc3c342578126022408c8027011608d430a825688ab24dc6ad4127812617f407380890116049c010802708aa24ac26583310989132e013892b0a36132c1988d5a88ab024c4ed8127004e00843a284550b8a08dc355845c88f30d1c693445593b61d1465287fa824f024c07385f70bfa0acc9bb85c9120e11544e88093120e03ac093824d297a4edc044808b0536007416d80b10ca211e43a286eb25d61454a178ced10fa05cc39f8f471c3d27464ed89ea88ab11544ed801d13d618e22e4c37d0b920074a39959a916f0d344aa88b71702255a4c6c37d07320d3432089908b17420c77290048a13407c8029001036a3fda1c2cee50bb641a49868f98862f423c84190051f16421c0209164836b179402d831681cf039c24f941d022e046c240809307da0954159808901160a6c039801d01ee17dc2fe81b504ca0adc316851728f6146465688f92d1234d41c286030b8a186c163861712be133c11b84350a82015c6e1850904862c0c76e854513a251240a68e5322f60d9c2ab88fb174d0e1600e85f70bfa23e43168265195a1fec1c2858b07ae0f541e98057059a142401084d10d060cdc2a2458b803a08dc2c5950d0d06588c49b43858dd61bbc1c2867f23660d7c05448f98c260b4452186388a1300746178c4714ea303c5e28c550a12313a0dac0930bfa039c24f811b003a0b6c0da861128e6336a2a0ca7714d228ec47c8a72836b024c1f680e70236127ca0e82b329aa146428b82db003a51ec240829b05ae0f0430f801d01ee007c2f68aa511aa015c4c684cf194e274458194490bba45ec98687150aae377a073c0930566039c0da95cd0bee17f44ed94d5003a0b6c37a8a4f0bd906d60638093036a241c133851903da0cfa0dac0930226022412a80b5283a335414d81b50632150428b89668a83015c7728fb515fa10dc74b84e11d4d06d6089825504c2024419f40e7836a0b4c0da8113016a024c13280e70042095404480cf059e507466a8a17016a08a43778b83289e5a3c2a08ab30d9e15ea50bc093036a044c12a826501ce0b3c1308f0e836b024c13280e70042095415995cd297a47cc4ed81b50bee1dc6170877114c106d64ed825523e657340108265003a177c1688a1728fa06d47b19342836b184c1688265199e06d27b1c5c32d1d039e04580e7120e029493a4f61a14e3b9480b4f5b803a550a771c5df06451f262f48ee289b7136c3e44f598b3a3ab4a3d4f55986e27cc2468c2c9ea70f5c1e881da9c9301949c146f180fa2732148d14705221bc42884ced8dd615e46768e49037656c2742ca9f1d0a2cf2713c01d0f012cee12681ff02ca05ac59d477185b600741c082c5057e460432b8e26862f202417283170ee13d2612a80eb093e04a27a3cc0f18aa0c2c5c94f3395d6123c5744f298d52582a791c01d2b313c8600e944d2dfa129278fc01d0a713c5e2ce96789dc34f1c52c49ef8a1a32fa35ec6bd13de431a63cd0c30d764312182c423060a08da5cfcb9f18f136162ce8d850ae93b36b2585c3107d2cee0fa8b3b1689394e2eb92b72d3138c65528b0a980b30148a58c3a98430c4456548259ec636dc78b4787845e1bbc114853d0f0e394c7188ecd1dc20d1c3cd453788fe)) (q (ReplayFast.packedGroup 6 0xcce1de8317258616842b7860b093e00041e1820103fa089c06889490c6e396419943bd862e4b0c2d0856f0c2244fc32943bb93de08d21c9d259081d0e162b791b8869332c475a8dac8667290c215847e862f0f1496185a10ade05acb5a86d1148621dc35485e90bee024c18b8ec71a5d0c5e1be8d7a827304e467a42e9807250dca6042c5807200cc77442a78536592a135d3ff266e1e3a125c16b009d084624e916283db069494541c39d5a12920dbc35704e64dda0dac2732365066637c841d04264bfa0c4c41910bd047e188836b07cd045e21a83d5093e11ecb478d950a5605ecac18210822705e4b3340e781ba481c233872a8113022404940bf812604a2056c48f0779022e3dd91ae804f4cf499440038126022c2fe9153017e039c08980ad0006009c08f811702364edc16d9689056e573c1e083a915961c5471c8be081cf044c9db80e71829044e08980ad004e047c08b811b0902024c07382b3003a06240cc88c515260b6cb4481b5073206bc51e41998312039c00e8c6700060d9c0c48113015a009c08f81170236120404980e70566022404582db2b365a241cc81af036a2dbc0cc8cdd05921fea0dac08901160f5c8d982c1126e322448341af8616589c4754199aab22dba0c4c189017f024c1599567004e045c044808b023e33741af80ad02360b6c16480be83130074073802701260acc0018113094a12049bb817d197200745df8a7c82fb2dac1b38a3a824f0c2c47592992549044e9db80e701bd02b69db80e7015a037e06f8c15048629ea06fc24b1cc902b630f80270902024c15980ad01be044c00e8a7c81bf049c00193b7003a037c60b801d177d037e09380ad0c3e000c0138093276e039c159801d094a4ddc240952101be19041b38b6a824f009c04985fd0bee039c15995672a2a259c1ea801d094a069c4f5941f2df9044ea90863b0c8246cc51d40df8902204c31d864123662dfa056c093056602b4ab3835f11aa02fe19587fa815b000c9db80e704e902a61be8ccf1a5d000e04982b303124ddc0548e25004e09ec044969512ce106400184610bee17f408d8481276e039c14d8073003a03dca178515098a02b406f814d017e37bc08c8316817f00745d8959908860b5c3f083990f821d243e1819914bd02b6802901d205640942708f468153000c013818901260acc9bb811b09024edc073829b003a03dc05f8099022640142848bb129ca0e6416b4003831202a400186f3289e5bf2001c0930536000c15985f70bfa009c045808902360624054812728721da43938ee5008209949bb811f022e039c056892b0c9a11ac49a94950dd6136407b851b1cce143404c954d12b21a0c64580bd1f3e0cdc2b9818718b1049e07b8f99007202b423590e312a21c9c3b48127121502b613296fd016248dc688948900561ab419984cc8153000c13280270312024c159937708c217dc2fe811b0112007407b969504f602b402b8f9921c60c8c01c9165015243aa056c27b01260224b4a841904ca046c24085fd276e17dc073808b053601cc2ee94391f6a01043b4872708861f74418817d19ee53f40568e2082fb007407b917b017a25440e08099210e392c50c802b17620c8c0db859480070994013818908c2024c2fb85fd0236022400e80f71aee3e1480e803b00065a5413d83232042459481480a9954a3272001c09305664edc802801d26ee039c5d88d751fee046c7c28d7704ca118408f81170bfa17dc14d80f7203e40ac00190250286241c29982c5059214344d180a88007176402d85e50076138433b840f0f8a1f3c3e587050eda200c3948841084a038413e800500061a1c0be82e922da12ea0c4c02701ce3c72089c12703120a9c7c440bf81ee024c14d811b017e047c08b8113024e06246ea8f8920da09848bd8385120e070426c8d2283134c347c58f991f0e3e6c02085e51afd044e08f8117012635dc8028ff720020984172834d120d02fe06f90051f0a3fdc80f9001038651542f2805b017e202206fc113024e4c3406f41278bb617748764113a0da3eeca84906881bf3e647d095091ef5009e04980e705660a6c00e802729b6044c0c480df024e14e487e908921e241648118f9d0bb60c2c2f28c48824f062404982b301ce009ca6d811313b652f49db85f70536007407b8b5921fa4224878905920463e7487285db0bca236c0da805b00721da48358dab0e4e0b8c0d7812705a21dc20d7c0990179037e0c480930566039c01393b70536007407b80df16b2422482c902321ca0c743c588da81bf062404980e7004e536c045801d035e037c57a8a83119229bc8789529151a0e641dd85152cb5037e00e8093004e044cab781890e0201cc15980e706c6276ca5e81ed01be36ec1df8b3a81bf037c3bd8ac083db00740498027022655bc0c4870100e60acc073836313b617dc14d93392a6607b41358bdd18e223743bd426bab7e0f040c38a4283db14e41c941af8312024c15981132ade0d8c4ed85fd0bee039c039801d134a2f6c54981770486066c1dd89eb0e862c0464387bb2a1d062604982b301ce009c089956f06c64edc00e81890c3e07b4a6a826b0d8609ac0d7834912aa2ecc5c38a63183a0b5c1d483c10776190c071858717ca30a450c8ad103461bdc6eb88570cbd0d2613581af05ae0e641a488c5147a0eec96d8a1907fd) (q (ReplayFast.packedGroup 6 0x2ca40c383d7045e09cc15a844087df0fbc239c51718210fbe1cc80bb143a2f84600856318260df423985f70bfa0f0c19d8a43121a005c2a18bef06560fba239d67d14be2f8405d8a1d15960e642b18c130d420204221851917dd110e0bc82390a9a07b40ab86d8881702ec50e86a71826160c35186a50dd62b2c5f081a307960e641be8591047e2264600840b1822297c0bc84430b2a20ac40b871725a2035422284732d0a1fecb3e885f0832106c23f8c0c88e702ec50e839906fa250a221c9432ac1102e05d8a1d18022b2c11f85910d461a941cc837d0a2a39ac31a80172d0a55842f5952d2a2a20bc3fd8a5f07461d0ca54967c87df0fbc1d143dd80f6284a05dc0bb2b862b2a05dc3a101750d0613887690e4e1d843e880390c0e027422692b9018214747a0430d8bd621fa103c4ed0f21041e156871a80e3176c01982ad1215014e1039051061a3d0c0299019054201c486b8341219a177421e810729b10d068ac833e820f041c83f430d88860cfc001820720a240641868f770f9e1dac46d907e861b011403890d7086e4cd486742bb8876518a14fc29f297d01c6038907e841304fc9f9850b09a21aac434846f046d01c6103905120320a7410490dd0bae01c43b088db297e43348ac8fce80e301c4868830d2032082486e85d7040e414414e87790eda200c07090cf1b3e50d423490cd20ca010430494b905763e5c003800b23a636ac28e81b90b5a140c25e850b21b101c61a08f972032081c828807111b611ea038c3411f2e0c341a6820720a2406414e87610ed21de43b687cd10ce038483290cf014a17a493590cd22ee0f7490e8f59085a436c26d90d92b1601c21eec3411f2e40641039051053a0c343b0876d01c2433c8bb9377056a2c321a0c20921ba40642eb820720a20a7401c96990ec21da45618764861b406410490dd0bae081c828829d061a3e5cb4c87690eca1c9c423834121a226b44a84341840e414417290650b720ea4688431d8bae288446d430d840e4144172906505c6406410490dd0bae49ac86688db0eca211c1a08f4302360b3c2dc90d1231a1964186831c868349ac8668341219e10e42624341a032081c828926b219a236c3b288470ed21f3402082e520ca0b8c10490dd0bae50d4868918d10da1964186831d023a045426c8e37019e0b3c73e8340863b12bca2182cf23e90826103905104120c7417282d320c90c76103905107ba19c480c831d219a236c3b0876d053a038486782b50fa90f7680c820720a20c7486688db0ec21db43bc8209053a0b4c83282e501c2219c867827b21a10c760258209a0323e5c1039051053a082418e90cd0bba236c986876920ca1c9c1ee84ca863b08242f191591b464b147e790db09b213c40e890d9026a1c92104d019040e41440808f432cf6433446d87690f9a0a7477284d901ee38dc18e90d91b6a08249c190db00be01845e0431da032081c82881011e8659ec86688db0ed21c9c2ee829d063a0e5c174906521a20f7616885b8863b4064103905102023d0cb3d90cd11b61da4393829d1dca13640e080b704463f3c27483dd21b6432c134c6cb27f9088e02295ee840f12947a184a71f2e41fc80c80390556081c3b48268840f102c866907f094e3e5c2528f4302024064155871d040e433c02a8d6b22b23f3c0c790c8840f1ffc393840b219a41fc2538f97094a3d0c08090190556098c71b85f108c212ec86b820721a211cc86e96a928f219741118765093618143c68847063a18a41d08c8e8977102c866907f094e3e5c2528f43020240646cf84ba881741fc2538f97094a3d0c080901905561774a1c87690e3a1c9c3e684cb0816435c2668fd1219d133602a84392df5102e21e840a89973e5c80c84bb92a24342253c4a720fe12ec262d019055649ac7da90cc897712ec867806f0bd610cc19d917f059e2e8a25dc43908f5129e7a184a58566024a23dd26b21991166393919288ab05ec8bf8ba288875074866441d8d3e0e7c938402180421a3a1e2cec722820d8a114c229078a07941e1c37d0bee17f4628433580560a1c19a41ef8c8256520f2c31703ca09340678003128d07960f781e501a20f0c12541ef83de4b121e1c1e5078a2cd20f2c31703ca0f145ae84af0c6218dc114837d0fd60f0c2fb87fb249e289433a857106860594ae9871303d6078420e85c308860ad4a678406888718dc2f78a9105ad107602b8d0d1b1a2a644988ec887ab442c81691050bb2376a1e1c3c50c6e08a42fb8a2503e65a4a1d9d00f217648146ed422983ca0f1411480d101920f0c31b82d3076626744b182a316150f0e11483c50daa07cc1a14229878a08a42ef82e0845308a41e285712c2108a611481e5062e521c1ea8601133a12bc5ae841d08621a9c1e1441d9ea6380a1eac0031a1e0f14a4381e50ad608a44ce83c3878a0df418b8017124a48cc2f485c30a3645042884229878a07e410081e51d9a521a0fcc22903f107be02587f283cb007418b81e5094e18d41e285bc83cb18d41e282e1078a44341e183d50ae249e405a8b8303de079406486490c6a0f141be86a90d4a447420e823508fe260c754441d81ea516a1ffc9fb0922314a1eac63523710f0e31a83c50daa07cc1704385812a016218bc31707090ef62f089628667010c08d8458862f0f0c961856f062e0ccc89686350951) (ReplayFast.packedGroup 6 0xb8c4bc930d000a02f42d786031f7a0264166837107020c94029429d9f6e0a749358fe4853b016c7808fcb055609fc4b9803312161d944238ff3003a19646ae888b231a3fac7f4810508723f9c2f487c9286a53f40348d6303c60b62082c1051f9509fe7e5827f00b63c041578fd884ff09fc7c0804b1fca01743388fea84ff17fc02d8f011f960404775427da86a3fa202ec05d1f6e222c7e5427b887a0176780805b9f6e3f2c13d805b283a3f9402e8feb06f63f9c9cb84370b5255c47da427b9f9601747f5941d1fca536c7f38437020b3ed4070c2a91fb1016ea0e8fe500ba3fac14d82b31f963ee446d87610e0a1db407094db1fce10dc02d85e51e3220247f4862d1f790386a0e8fe51f960acc7dc88db0ec21db43bc829b000600046ae81051fe617fc13d8f8105a63ef417280e110ce3f9c7f4966d0bd2184425d427b820a3fcc159941d1fca3f2c7dc88db0ed21c9c02e8feb24aa0a72082c2b308c250747f28fcb1f72236c3b288470ed21ffc3e6829b0bba010402e8feb1aba187c7da865d10da10dc18e86290c4e3f9c7f486030c0a1cdc4b385450a1e09ec7c082e1020a0e648bd8c8f093509ee23a8acd0b19017602e941d1fc90176001809305360acc7db8fcb1f723f6446d87610eda3934a67805d1fce016c2f280e104fa20241718345068e3ef4029857f04fd01760498fb71f960acc7dc88db0ec21f4402e8003000235740328dc704f6536c2f495e91fd211847c0809d22aa112c7f986030977177c7718638853b12ec7de405d80060174159809480bb19c47f9941d1fca3f2c32c8fb900ba3fa418e8fb680bb19bc7e586711fe650747f284d11fce3ee426d85d51f6e000c02e85e500b63f2c14e80411b560b8c1728fbd0c3a15fc16644db8bca016c32c8d5d053617d42fd8fb71fb250e418e87611fd21db413e8809068e3ef40298423246d13463388ff31f9619641bd827b1f6e0acc7f4831d1f71133623494668043184429294b52be20082265c649046d0856aa6821508fd0af633882bc898b57a46a7805f00c22b3225ec4fb1a3d12ae8bf8bd32a290af6761866b003a000415e829b095613fc211833f22b252745f642bd803a3b0c31782bd0cd600044658483127a13fc25e8d2f05aa0cfc7779159293912f63358ec30c5e0074000893d09fe449c24190d5225617cc2ef83451b2e0d7c3cd847b222a4a148ac84bb85a20d0a23dc22d06c233ba1aec9290d7a31e20c1c18306b911e65ec83671849111627d8d0486332b4c75889be84f302d48ac8319088a02d48ac8279067511160f880b522b209e402b8049149650e43b0812b1dca08bc26c85b102e65124096844500a6262476b4445808208bc27084791c5d002e0058d26888708bc139809322b20162205c00305690cd627e9358817f03a405f41bb837a06ec19a43b381223a0c19a835b0a450e8e1958ef4873753f4191852d060a0d82181d34710f1061e05683030736061a181c0bb14a906fe36a8343067604f417083912ab502ee056818707362fa40568187073606fc05d851917e902ee0c380bb143a0e64181844507865a14b3e836b1bc10c0e0c38701015a0e6c05d8a1d04720e641be861f0c6a11ecb428b77091e21c41eb8813106e18ec3e08ee3023e17dcb3e41bf815a061c1cd80bb143a08e41cc837d17de06fc4d88e6b0e02490430f863508f620c441b968516ee21443e0848f07ae197c08f863b2cfa0bd62fb8ee2837f2fbc0568187073602ec50e839906fa158c18186370c6211ec5bb83d70a2e0e8c2fb83430ff60cec51289eb06461264682813d25c20b5caae859f05ea06fc2e043a3815a061c1cd8bf317de2fc4259847b16ee0f5c05d8a1d0c6a1534b3e964b1d9a0dac76090fe860702b40c3839b017628741cc856317e61b3c34d851707862fc4b3e8081088502b605d8a1d07320ecc4e08a13015a102c5748ad507460c0cb5a8d8500064772205c0ad017628741cc85911cd60e8e1cc837d0176287431b83b31382284cb268acb08f62ac41eb91b30bd627aa056cacb076627045098243003a5a1437f80bb143a593428c89b115aa21c441b83030f8202b48d9811f06ce59f414083a2815b0ecc4e08a130a2a2b940bc851913620074b428ad5073257b405643b3959612ecb4283150dfe0ecc07b80bb143a0e6456a84af0b3a284c838840b060512ee05d8a1d0732129e1be8230876702ec50e8399076618d42de444586fa37d21d9d685073202ec50e84452cfa2b2c18a84a707860d0c1be86370c62080c3fd867507651116565844506d6284a222cacb2d0a2b1405d8a1d0732129c466831515ae111457044a789262b52222c7bd10a21efc3ef88eb0cc62ac430f915b2d6a25b4222854325a22b9a19ec08104861bfcb43811e86072ac405d8a1d15960e641be847b0daa1b3c2a18ed112860f0cb42967d06061bfc1b5931701022ab4574814d0a2e146419e8bee88f7090c05d8a1d07320df430f86350c625a14320830b2c560dac1b3967d0746574c3fd440b87ae02ec50e83990ac62b5407b837d14265b6c03e83a3086a1a9435185170a321fec7608bef24f259f404a836b1dcd0fbe9bb8c0c830f2b2c05d8a1d07320fbc4d8823f08161b3c88686d12d0a187c2a1863729a6303437e8597106221440c389ed1db24e1c5bf8441a6ee2a4494141878006)))) (q (q (ReplayFast.packedGroup 6 0x242c3b288470ed21f343b087d1029a0f4c1eb920909b208ec6e7944d1bfe0ba40299161013a1d64303844d0382383435b8e030a3a531211dc5dd0076242c3b487cd24123ed43b288470e4e1d843bc930d04760e5a221c5470bfe110a2a3c27902320f441eb8a0682e7011427d8e4d02e5151613c8b82870b00741c2423b84764624a5c93fb072e1e3c2ab86f724921d449e845418a1621a2299c5eb1d11148e13186470c963bd447245118dfe37e2284c29b2dba01fc04089b689eb04d46d944e9806e00c401f8eec89c7138c0e78de51fb5025e0ed80970051136e3ea95b6805f00bc91f4245848a5652176c64105d913560c38d8a88b702d403984812909105e4b884f5082e00440098cde8397175c0e540ab815603bc22d44d1884a16b48b744c582361312043c03d0b4e4fd40438768898304e4aad44bb855a4fd224dd3f500122bfa09dc57d0aea1b244b64139827604e469b44899c9e372a196c3a906590eb600e83ac817f02fc9344475aace24ba029c5d700a5047e121811e83db15340f6437b8b7e0dea230c2790e21102613c840887130bcc6954145828a0e22054c01d015111760f482790ebd115e2c0869287d7098c1f5444b808625aa196c37d0659111e126879687c30f641f043ad81522f7a1c0c5db0cf10dee2db84c086e317a43b141bd837a1accb02432590561e1441b83cf0eae0bb40ba933e863b0f041e14317877e0c5a150c01d05420b8218bc01d019e573c150c0a905ad0a7679189c4851b1554142d325083a586c416861f056e1d34a8082da84ff131c28d427d87821b4a132c01d0ff9079622e8c9708ad050e11c823b047a26d2061cc2b0aaa2b4a054c0a904aa030c16980e5800659da054c0c301ca050c06180a90c6e2a42072c0e5018502a606182d1057e38c405482d30006030cb3b8865051a59220a1d377038503961698003236d02a606182c105a20f5c1328343067604f448382b51a4a177c1428281015208da061cb5b01860eb416882d30006030c9cf86370c265134166801901ca049424094e320e2187c48f847f02860ad41b1887f0f61050e60f82891935030e59482d3018604660018d0e8187030c27d969281870b4c30985c301865734b3f40c38b860b4c08c861304ca15d428d80031d9a1fec09282b5098e030c3908d2a8233000c1688da72b5d01e631a86372bee300403c811903ca258c0c38143276626ca03cd5f7180218d461b80790622046459f427ba5060adc69d411984f6046403c427babee300431a8c3712b618dcacc831507ae27cc07489210b7e069c7714079abee30040f28ad5047a18d461b861f04f601e45c6411983ca0a6cafb895b0732061c354923b02320ad42f5833b065e005a08cc1e50006583c08c427babee30040f28ad5047a18d461b895b0c3e0f5c0a196290c7618fc7718c2d0bd64dda0a1d5f70d22061a08cc637078204641018342823318d411495f7180230dc4f983150782050c60d95f7180218d461b89f3062a2cfc0c3869102325c0a0a1d5f7180218d461b89f3062a3bca08ccc37171a1904afb8c0113e60c5437f861f023209cc43d8785109a198208cd5f7028602d4600827b062e061c9d9811884f70e64afb8c0118720e745f482d7058e007a0a1d5f7180230dc4f98315048e187c61a8b5d095e050c58f8b8c828757dc6008315211230d4123861f02864ddc2448c2c828757dc600828102332ee41b38a68820b30e42a38c328203183432b40e181d22482042c0850dfe1bec6354085982e1bdc60c405da86214942e28f6b09aa52b40a14005800a3fac14e805d1fc9016e2348f58800b3edc02d8f01053a3f946ae827b01c23e047da84391fce00147f48469299223d411b4005810a3fcc02d8f01053a3f9400280e11f0209ec7da84391fce17a4a7e94390eca211c77284d9022a00d46ae91610d6e04042ce8acd0af904060428ff3053a3f9408c8ff081c3001407b805b1e0209ec14e8fe5010a3fcc2ea8fb5261a10e47de8fe7020a09f2002c0e102023fa414e8fe500b63c0401a80851fe6001421c8fe70bd2514c7f8811904f70ab47ec41198c0e17544858ee50ec21d943e8884722c21cfc2a5850b088e11842164105810a3fcc02d827e8203016c780829d1fca001407084391d3a3f9a070c29d020a3f92042c29d1fca3edc07080851fd609ec7da408580b63c042ef8005053a3f946ae87f7010a10e47f387d50bd20ad4a788118810b016c78080051f96021407b8101095e12a47c083ed05a64a0c5c74085853a3f940708fb700b63c0402085dd12161da438e80051aba3db40428fb900a201543868fe72d2a08da070cfb701c23f2a14ec2a1040a0a7402d926b000a3f2c18e8feb024a526a18ec4af0386251c9bb825306370ad43c042a1840a0a742f09153002a003c935841100b63c040028d5d0bd613e428a8ff127de3f9c21d8feb095e070ca6694e32a6a0a844f5887c854346ec4a9429d80b63c047db82a10bc210448a9800f053a01547f385e90a2a10ca150c05b1e021784002829b0542258c7dc429d80b63c049358f81053a467c7db429d800a03dc08184af1fd509fe780897d1f9508162f08ebc817b0a6c0494053813a5a64102860705d2153c729400580b63c047e5829d1f020404017827f1fe619647db82ab12e65aa43b087690eca04ac393878d0636) (ReplayFast.packedGroup 6 0x17e44cd82c319ca14b460996e91f9a24f433e8baf180201fc0c581bd16c6024c4748f4b1e9e3d342ce851f1ea106f612493c5105e1d0c71d418babee008c0de8c19140a0c3c5aa4023a76e000c0be80230316008c2a1801d06fe031c06680b5037a08ac001817d01d256bc163808501be0b941d882ef08864a9c96b82b726e25b5a011c01d06fe031c06681bd0456000c0be80e92b5e0b1c04283bd079e0b9417382ef088606f400e800302fa03a4ad783cf05ce0b1c11583bd07420dfc9538023059e40bc1558f5c8887195429c42ef847a0e840be899b264a4a74415883711d21e9c3e0890905dd0f3e02983bd06fe000c0be80e9003a56bc12a851724d6267428c8cbf1cfa1cfc71a43bd80a60dfc001817d01d20074ad783b104aa145c935899d0a3232fc6078e7d0e7d0ec600e800302fa03a4ad782c714be08e460b837f016a06f4115808505c60b9417383b117c221cc1ab43b180a600740be85ed2c390dfe0de801d0456000c0be80e92b5e0b1c04282e3024a32dca6694e30902037c17282e70b3220ac41b87a70f820bbc60b8a5f06ae4b64375967086af1664416884b0e9a20ac3d3818717c21a7c0d1841d2c364f1c0ec91b52416220ca5c877f27c90bbe00e83a107c623a41b08e5f063e4f1cb6b422b84563062173c2e5058e074c2aa822a858f0b1c55142e58dda2d42115cc6b06222d520e9c8af182906f6172801d05ce08a40de8acb14be08e4599800302fa57e41e086912e3a0adc05486cf030e2f8434d8c01077a068c1bf80812b7e1eb47af8f0d1eae02d43a9950903a506f617282e7045205f41158aa305de4a9c1d882b70152061c59381a3037a150c95a95bf0d3602d472041bd85ca05f417781bd254d0bbeb2682e484570b94b2682e5003a0c4453e836b05ce08a4001817d0762061c1e0822a85cf4e7c172d55502fa266c014894319c90b1e6108aea84f34edc52f402396aa024c0be80e92b5e2a8c5a88555003a2d4c37b92a725ae0adc59380230cba45120dec0a92d69062e2ce91dc82fb57dc029844d031625340de8a0705ea17b40c5844d129a06f450382f500060ad41398a5f062e0a7460b817d058e09e45d88f49181a1214172878905de0adc16d80cd018e11d428b8dc285cb1fd497a847284f330645658239091e22bca9687af04f10b1e2fe85f707523bfc6e9833a84f32b2c05d8be1260a08c6966931c837b17fc226418b889a05f4185818b0bfe281c18b8aea831705f4184830b031629f400e89b6831705f4184844d031617fca21418b82fa08c41d0823d089a0c2c4c2829b003a062ca8787bb0f7e1edc3cf87df0f4e09e45e5817705ca2fdc1d482a11c7e406c0de906705a60b1c86f8d170c0e4aec63193530ff506f61e782b705ce06f494b821885cb0f3c0d1931d05ca0b9c1ab86e5043109e6b92827917ed062e0be830b003a08c41d0823d06ce2f2c0c58bb10a3231540ab85572e4a2fdc924874b04f31e9c0d1931d278e1a7c173831f26da45fc2c28c5c83170c2c1b38bcb047a0f3c2c08555175a20ac41687a70e9a09e40a6818b2e222fdc0d19427263909e62aa823d16e24924631899317ed08c60be830b130a0c242268279288608c45024279930a007417a8c6a82fb11341a68b7f0bfe0a745038b9b0dfe28ec18b8ab108862e64ad98871098a20ac41683db02fa1e9c3a6827905ea2e7213cc2430aaa15340a6815502ae5c445bb82790e724f1c2e9940688870c5c5588a3b048617fc5cd834d0a8e0bd41ed817d173a14645c981570aae15343a7874b0e861e9c3f78817088628ec0ab81792c724a340398b971e92264c5c88b77090a18fc20d931d128a11922a6d6a124922e5c4c98b768a8f0d3418b8ab105ea2e7451d88750a8b14645c942f580a60c74b2682f4898b014c1ec94e5062e2ac40c39533173a59343548236889b22b43c044438a2e2e521ebc0eb2b5d0f4e02994c908d223d447b8a80837311a40dc43d1a89a39521cbc05303d2513468882f104c20fc21cac649272e3a6a1c7c5e124da0a82092c00302490dc600184ae8607014c26242d1857e0bf417c82830dd651bc6b3839484f34f74448886b029a1e9c715833e84d319241b8930084770c54994423384824a549c6422f857e0e3c113830283f358d459f41db9eb612ba0a1c9e32919046605b8702813b176c0434097831e07440ae4057828658244d7405380ae08bc13982b5283a014a02bc05707a2027411782730466025a04ec3d707a2389c02bcdef1c2e014c8ac8d31045e35b452585db0b4e1d843b3812b1082514470394231bc637aa029c05300ae04641eb83d105a1015e05a854480a7076c0298dcf07ae0f4ca268dff00ae07e413c8cf10076027413481c101821c9c3b48057149608ea134cdf107a60f440c341f99be20f4c1e881872da607e20edc1db056e014c3aa8b8283b70adc029827905ad014e02981db04d10b46503822f04e608cc1e885ff012d076e5c180b502320f5c1e88a0707ae2e0c05a811907a217fc0ed426980a634c402b8d6d2a12385a11dd4391ad9014e5258279088635b408c80571f6a014c21e8437195239246fd40538886014c70982d11b9e09e467880571ada1774525803b12161da4393839703823b943e68e0309b209e467880571c2e233c1348e0c80a7015c2218d6d0bba292c13c8cf10076)) (q (ReplayFast.packedGroup 6 0x74afb81b7010a090c0a083e30f761e7c3a18177037a46cc1398353063e0cfc0a6948c837b000c69240e182fa008c03c92a729aa03842fe83ad11fd03861b38079003a57dc0db8085048605041f187bb0f3e05f4a6a827306a60c7c0118283254e1bac4cd80cd018e17f419f80e11a36332a0a0c0792bee008c0be83990282061a0dbc17d004601e40cbd5f901520c7203cc2ef00f1064e416874d10561e9c11881d8831708f452f414181d2266c16840fb80a605f403c80e9004603ec084826101220ce4167800302410426160899b120e59dc69280cd045503ee011807902fa037602980e905f20a0c953899b0bfa0eb416d9623019a246449b8c8881ab014c05d817d00f203a401180d504aa037495382f9050617f428c83ad05b6588c0668e7d1239037606a807904aa000c0be80232cee472c06682cf056a0a0c0a08461067103560be807901d2008c4cd80d526923bec14088651cea0b040e189072395035606a80bb00f2008c0be93b704ea03b406e836717962e9c55e8bb9162a123c4388bc5105a1d3407d92a7056e02a418e82e481f701e40be93b704ea2f2c5dc848f01762af45d380df01ee008c14d86552c9a14540e1871505ca000c092926b01e215540ec8887054903760be8023276e03b413a8c172ac21bf4a7b882b105a1d3442580dc81db58742fe83ac81bb05f49db8baf129e2b2c13a802305c62f8406e92a72bf218ec22b871481bb0adc054831d05cd035603c827914f629f4534848f017601e40be80d52366535415b82bf2c9a128206ac3db14f629f4534848f0176284c03c802302fa0a0c06a9283254e57e40e186eb0c9e17f49d3863925f60cb447f8a55016a4c1206ac02302fa0adc05482bf063a128205dc31700f357dc0be802300f20dfc02982290176257c00f95cf1c9a0344af48dbb112a01840ef81e9046902ee1df899b050602ec1608ded1b7502eeaf482d680f305f403c83a9057e03b416b92e1068501e6011817d133603741d8807913ce068c50189ed0dfe398c1de80bb00ae27841b383e30f760d543a1831f032e053419f40799cc601e460b80fd01f60d9c06a40fd804605f44cd80dc80f3008c0be899b00f20376140955d12be1fea03cc3b1062a2f840d18e63017603ec06e875300f23b14722888309260b2c28c818a81f72ebc18a8bca81bb0ec40d183cb1cc602ec3d680d502fa0d9c60b81bd00f20214762869f263a4f1c15b834b250620f431f8c0c80f3014c011829b02fa1adc1e0831d2e4218dc03c820306762c2c69784930cea108c36883d50caa3d6206ac3b11cc605f406a8c17179605dc06e87bf2a1e31ac34883c101762fdc71f80fd029a5c8206ec7471c8a4e6473140d59cc60c545d783871cc605dc1e68315129e0ec41208023053603547858cb301f61e843a380dd0326068c0e28be107523d1207dc023056a09cc7318177062a4efc6088e452a36145c60a40dd84821d1c10c819301ae03640aa814f12c903567318177079a253c1d8824100460a6c0be80d5032605340aa814f05f602ec5f081a301ba0adc160960f01f606dc3d587ad0f3e042410c41b78346379c1bc40fb81f6035c06c89651f0904260be85870dca06dc60640dd834609040be928310de30342c380dd0e2e1cac4358109016a074416b82db0782187c042943b1d890bee1d482bf01da583c16b40d59cc605dc1e683b1048205f43a087430f3a1e9c20d80d5057e0f3c17d40d582ee0f340be80bb17c2068c0de871901aa4c3c17f86dd25e106f60be85870dc206f4606441b8dd61954606858701ba1c640cf81a32ce22f821e7c2b300450ef6011817d02ee05e44f08ef913f90ec65758e8d13810e1e03e8e4486ff36ec01182b505de05f4011899b05060dfc6f6894126dd0dfe3278229003e0c3e45595ce85df17fc01142e797c22b2c60a961b18310b965d38abd1792586c5e642cb98aa331c4fd42c7892612144fc422b9cba25820ded1c52505062e60a8c1917c2061c56581d30346586c20e927b254500a61148b54804705f44cd80232bee00a432585f90be606f44e68b33167e0f24123822b086a0b1c465852d16922c9c5a7858701ba121c0d58a2900fa062c28b8b4d02f21f6c949418b804657dc01481bd167e27340be822b058e2d2424385f9133617cc32584350a5a2d3c4658b271666062c0e18b512336187c93e422b831657dc0de8b330df6008c4e68247005217cc2fc817d0c96266c63682b7057e3394593852d073a2d3c96987a70f6e23a41f141bd8316008cafb80290be617e40be864b133606f44f686fb045631b44f082b7057e0d9467289e70a5a0e744ff92d30f4e1edc1f18243136d08ae01181bd2bee00a40be899b0c96232c4f385f90be610d429689ff035627b40c5839d27220b1c90e89f90df627cc17389fd083608ac28c80930a121ff40e18f688457014c4fc89f313fa106c4ff817d0c9627ec760854b0966447c1658f590c3e466a0dec0232bee00a42f985f902fa192c4cd830f180201fc0de8435272214b411582c7181a487406e82e518220b9e28a8b8885cb4a4c3ec846702f2297a163c0530bf2266c2f9864b086a14b4941839b18c908ae0be899b0c9610d42968c010902121c8cd8c0d09563c4a0ded5f7061e30040be81bd0902121c1c38c0c837b57dc187817d004600a432585f318da) (q (ReplayFast.packedGroup 6 0xe60dc83f50d72174c2c38039040645646a18d9f03a1080e01085850b0239a469e850b0efa316c13e8c5e807349e469e8d7d0d7200e46fb820319765aa43e984208407160c2c082230382157c10182708843161c2c28055055610942d5832083a3364c6a341b9804206e47439131004206e474391590bc235646d180371dbe074401091591ab20fd415c8ed3198212d20dcc3f50bb200840dc8ea308423b4c28581471d6e023426c84e727ae3b7a0a3c50b08d210bc44481470b4201b2210c02103723a8c1fa85d909c2023425a8eb70e1e016c3e588cf1dbd06e61fa80211cae108476984e1096a202c3b58e1503723682210c021084210e466c800307ea176429c8edf0b3a13bc2a384ed1ab2088c9c180450ba207ac13045478b0616040468c750a4a3ada29cc02107ea160c2c088cf09ce1f2c411855b038207441118d588843008401d83f50bb2161c2c185850b0215644228eb71da614e476f88cf09ce1f143e587051046115c210855b19b201440e880032706356229cc5830b0216742928c3e89ff160c2c085250b3a318204fcdd9013e39ba26fc0231bed13360118e0e8997228c44f88b90bb213b404644c58b06160446784e72ca113062788d12811b02343f1943e88f3183c07d4021804600820dcc5db05525302025c50b03710086025802107e9080e3b58826804333cc6b785db0072080c7078dbf1bee216c45f87610ed21f443e6808d081e380426c84e100423822101d6611bee178c962820309b234cc169c9d510c5012e1fa82d3004622fc6e88d6f08f2046c655803310ba1d8438287d1013e38042668dfd0096115c6fb4479804635bc16a88bf05a6374423c804b095e37dc42d85df0ec21f4404f8e011b52158ca0f44b989ce13b46aa44798ce2117e01188be88af161c2c28055087210821fac0231c310f4602085870b0a0aac02a843912161f4c210419580fa05f43968194878f186c07d4365803a591400e836b06ca293219ec06b050e117a0d3c003003a177c15a870d034e03ea19cc3c71266246217cc80707a109b603e8241105e20c43a1872f0336097e109817c832f15f484640a9930e4aa203bcb9300ee0d3408481972bf202a4b8e8691078203a404995af04aa32dc369847307ea24640488338832f57e405480e9012656bc1e08e6a83270c4419e410985f204240748077012656bc0c98c5307b200740cb8a8906d62be20cbcd5714ea042417c836b262d064e049801d23ba3d24240802318aa29d440e8c46821301dc5a540dd8c7e121496a407780ee0e6418b82a1019a596a03bcb93032e0c5c5c981bd05f20f6400e80dd00ee2f5c57c407785f22e4c06e831707b2286407681bd00ee04240c983d904be0d9c78a847884bf338c545419385f21bfc2cb9239105620b43a6884b0326230c5458a49142a295c22b865b2875064e416884b07b20d9c23c8abf1752064ca1d410984da2a1a03bc31707b2286407681bd01ee572c3dd87bf0f6e1d0c3a987a7021253844ca8a8715ee31ec5fd8c3b17aa492498e932b028200c40a7807704bd042618b8d5681bb03a412a80dd0212024411e833e8327187c0c942f9a76e303a0dec0e9050246cc0de82f88643175c5bc40059d2a0c847e284dd00090c8674a84df09d6430202ecf3721763f0c80790b50bb60c82029c05300b904ee029813a8273014c09c439b80a60e6a010c053004112ce02995348957014c265449580a636f21d9c0530765082602982088667014c199448380a63b8a239c0531cf90a46029829088cf014c766446580a627ba182c053060911860298d488197014c065445f80a63c12226c0531a81111e0298a6a8887014c5e0443180a62d12211c0531d8109de02982768837014c566440780a63732202c0530bd90fd602985c687c7014c48243db80a632f2048c05301210f560298446879f014c65f41e380a6078a1e5c05313d50ef602986148777014c54a43b180a6120a1d6c0530d8d0e1e0298ab886ff014c668437980a62f8a1abc05319e90d5602983f4865b014c3d4432380a62bc2036c05300d90bfe029870685f7014c37a42ef80a61702173c0530b1d0b9602984fe85a3014c22f42cb80a65252152c053086109e6029842284cb014c203426180a6101211fc053064508f60298260846b014c11a423780a6330a118c315092a58b20ecc05307750716008942a835312e499181a918ee155463a41b78aaa08fc99291cf03b105f61209310822f145c28c8255293203ac24f81170ca20f1cb4786eb0bfa2b1caed892a8283090c73940fd927224fa07dc053046d038652f807b1665035613285388177014c260407998ca070a011c079004617fc05d4079abee06dc07080fd157a2ebc5e6807901f6543a03cc079003a035207dc0e101fa01e4011817d0f7e03ec0768ba681f71d4c41981b701c203f45e68079003a2f2cafb8baf157a03ec0a081a311062f145dc88710a322f220bbc2b72a8d03ee07080fd148d0386afb807901c2284c0c581b714fe22f452f801d14fa0504042802302fa0b8c0768a5501aa572c3df87b70f721d4c3d380fb10964c7437182b708ae037412a8a7a81f71e9c0be931d056e4a0c9538a730c7655ea070c0e12bee2b2c11c81b7183201e400e8c17010a008c0be82e301da03ec12a8c1503a655841ab40e182fa0384011807906ce) (ReplayFast.packedGroup 6 0x2642528dc50086176472b809f1d4607ac3eb876b053e368204fc009266902360048083011a00841fa8da11a5232842249383195e207c0328d650e0a07ac6c1408d88be00841fa80410132356466c9469094a01946e28ea310b61f4c0f5408387ea00ec01c8d1909ce027c0208ce680130024041803900063252041c0a508bd0026004803b08be00e40108073010633fc7438e811a7a0454024811b028e023473d4185a3ca35f20a3c3f50d72174c25a880310b1046e01d80090106117c01c8cff1a7a045408e807309b256bc239408380e6117c01c83f50106046c27384e1097234647678049022a023208dc03508be0fd404f8063023a045404c8eb307a63a7c21c84572322159a04cc5d90131020e0108d590042117c01c8d1d0092045403980831da60236ad795ee81070fd40108edf09ce00d42ec8d810969002607b803b00420fd42c1814d011a00c40a3818f0396176425c818509ea046c70a82af111e002404141cb811a051c0c780f707ea008474385d300763a042758df7055e126c6be4147811a00ec0a38e42830b10e422b9191040d051e01883f5029a12e42ec80210b06103c3e287051006115c6e58e5702370fd42ec840f0f96208c22f806308923b3c064ceb3028e3a7a046c14d0076117c1fa808d097200fc04f80a58236072a04fc3f50bb200e40108d1d1a3202661c98448811b117c01c8cff023632ea029c0a7014a027a01dc3f500420234743803b00a607dc73086bb06fa117c0e88d3d0b3a161c2c185850b020324068822918de32146408569030a31ec20d84e501de132473d4053811a117c01d81d11a7a16741fa80211d0e174c2c18099008632ec6be81f30afa1adc0fa87610eca200c4238dcb1cf6014c73786070c4a196406684ae83eb02341fa85a7055637da0f9c08d08be00ec0e88d3d07ea35f42c184ef091239ea04cc08d08be00ec0e88d3d07ea160c04c84ef1cf6372c40581d98ed604ee4318d7c8133117c2ce857d0d6e023401d83f500423a1c2e985870b0604ec737860703b2026422787d11086031ca36862483b3117c2ce857d0aea023401d81d11a7a0fd42c080d3023a04549cf8df703e6139473d852903b2131c9eb41f3803a01dc1718b9e8277117c01d859d0042532409d408d8076117c04681d183e613ec05d408d8076117c101820b042a016c0468c990872350a046c45f03a216741fa858309da02340fa8439199a122465041f588be016c1fa858303ea12246c142158076082c101845f0b3a0fd42c18215042e33146a3843909da3a4413e8eaf0912362213ec5850b0213bc2858c72842f07442c285811abe018c6d28c5b0fca13b43848c991aa2115c64642158416117c1018f590b3a00841fa85831ab2336421c8ea308e211bc2f494fd083604ec2778ed31b96202c3b588631b41082e181845e8407117c2ce8581186907d622f859d00420fd46a18e991d4613b404680631d21074601a803f1931072e0118caa807700e467f803b19c200e40108d1d007e0fd427680631a12117c2c1859d011a344c0dcc48919cd02362c1858109de149463a40639abe1f8c436403b8072008468e8ce7011a344c0318d090c0e357c3f687d10ed6210c01d408d808200e40108d1d07ea13840e5406388be14946b495f105c900ee01c80211a3a0fd48f08cfb03ea33e41118071192900e601c83f50042228401d88b3114a018c46084eb05a5018e35c84c522b222e201dc03907ea0084450803b113a02d427788a5037222e404688c1027e074444f8ac70a16225c138965d0ec210e438288b503d604949c18063116106e601d889d082e074444f408d8076227427785d3016a10048ba84ed09961f2c8c1884127ca22a201dc03b117212dc76888b2807700ec6d2403987ea06e4101803b1b4a085401c820307ea06e42e9808d0b02082c10b84ff1a8e13dc1e842178076174c20787cb104611243e7876b011a3acc138821684170fd40dc8039040600ec2e9840f0f9e1dac43187cb10461124105821789fe366a105c03b0ba6103c3e58823089202342c084211d65080e26f82b909be080c01c81b907ea082c75784b5101620143b5882108923acc9378d4710c63622105c4df0b0a160421292790416396c62d420b8a26008413e8039037202d41fa853f0b0a127424f8c3113fa1b9c10582170db6161462f8c4f18ba1ae42b092771d9e366c3f39698884b1fe4400851324f1072e0e584b4840700e41fa81b90406137a210c4ef07a3167462942038b0e45543f48823089216040f081d11b3507862ce84f918a507462c39155092e1fb201cc4d907ea06e42e980210b0e44c4101803903a20f440f0859d0386160c2c0846b18d231848a6813a87a3161c27f81e19b2639ba0e8c20300720fd40dc85d30b0e00ec6d284ed042a13fc0f081d0842b008c70441eb8b0e1614a8b41e1840600e42ce81c309b24f5c285850d042a088c02281eb03c212cc130808e842b06e427f83f50ba6161c10a8d93198a3a441e88d88842b161c6c98e00807300e42664203807213342ce86b709b23d642b9820308d614ac07d420389b21adc2ce857d280615cc7ac85850b02080c62d82150a4e143425584b3095d080e7ac84d90d6e16742be94030ae6504c9a886af0d5617a4a7e84b3000224f4257403989b20fd427384dd09d600e473d91591aa1))))) (q (q (q (ReplayFast.packedGroup 6 0xc18d40a58202007c0e1846f0caa047400180a3056a470c06780c7019a078ca64964d027202941cc82d9073221fc15183430676596c1fc8145180e13cc26c825c814b040400f81c308de1954067811d003a000c05182b52386078cb268139090221fc58785431b923c0c6c8401f81465934080848100060074a6694e3051e193425982cb003e094c1b182a105b60ea41cc82b714320ad431d801d10fe0294463859b10561e9c74294e50a6a052cb0d81472a8e0d2c54d414b94460d9c58940a594322a9c58e8b61167239e459540a3820253ec0a58003003a098cb2685e7051e193400f80a329c60294aa987fa814b229c14c40a384c604740518357065a0de40bf891881470474b26801d051e193400f846b062e052c13185e7044a028c066892f0532006c052849903ea0cec1d4837f04c607441bd87fa814b098c0a580a3276e0c5c066892f29e204e408084810c760d0c1cc80230149081600e8ac114360d9c56940a59432000c102801d014a09d2147c1010385052e08094fb003a179c14a801900d659cc72f81dd02024edcb2484810c760b641cc878102950816ad6880c83c7179c08441398202000c93594e3003a5a2c2f0813905f60a240f14139800649ac2f0801d2d16538c09c82db0c2e0a220f1c2fb0c72503415a81c30882003cac4413980060074b45926b071e0ea415a838905b50406102849f0bce042408085170859042600e81a72c9104062ce93e90202033408a80cf04aa00749db8139133a042428c85171c8e12541e7873e8273007400187f70202031c0668115093e033c12a85e7056a078c141828f126e04e419f41e38202033400e849f019e031c00182b529a20b643fb811504aa179ca868afb067214641c18495067d042608080cd022a033c24f801d2b2e14641718255092a3c5c084410184aa127c2f38003003a59dc08081e2851f007448c967703c7548c32b414b803a037c6c580a5182a319c4078a7a814b5654b168c168143006451540538bfe014a033cd6300c2078a029c053014a19bc050926b0bf217cc00e800101f614b413e8c6508fe089c10f8333080e0162029c01d0002014c337926b0bf217cc03380a5038603ec7ac85170a5a0e140498423029602ec66b802304ba27d4752425d83ee56b20a5c3bf11560d0a033c0a50be617e4935866f1396019c28c81c280cf0e1405085f90be6007400080fb0a2a09742968f13089a4b1c033828f04fa11fa052c01d02964564025829f03d2077c02c817b0be2143c052429f82960074025915901761454148c17b00b1052e0a5851502f617fc9358384829700749838291003634dc8bb96950bfe006c07d801d0002004c4a485f3045253f42fc93f10a5a01640a5830519d50a4614f9307003a0004b4a80fb22ee17fc2f985f9243a4fbca7e805905220e6c675429fa60e0194037805884fb03ec29683da8097012c6a7426583b230e2111c0332c050866068804e842f1244082421593823aec50041e380be078a105cee5040f13b485d42038692387a0fbcd712b461fc46cc8db70d7242844cc8f3083eb05a4024833723ce0b6468d8d0703e7019c19e41eb8046162a046c08d122107666bc900e839735cc02c41b99d6226f20c2c01d0002191a004c0090649051e00493e2827700249a0411b80120862088c0090e2d0326004883a814f0bc419140a588e208d204fc3ff185d026637e95312afd023661a8083976e2b52031c06318862b6c2ab8c3a80c72b7c56c8c3c80a718bc16a83b10675012e04f93828077175c8c5403986ce100a010c565036609440fd4009801249e401c803b0012130401c803b004233841fa8583037100ee935800880434564004c45f007200841fa803b0012014c031808319fe3a1c74084eb09ba34f473d8d7d00961d848f2404b8e0a1f440258d5f1cdd012e09f83fb00960fc473481eb1b5d020e03180530076117c01083f509ce138476f8ecf1b3647943b087050fa2115c6af80c880c7014c01d83f50106176401a808d00c6103c04c87cf0ed601c2031c03b0106014c01a808d00420fd476f91e50ec24d2c401843900c502661fa80210132395a031c0a5096a00841fa80630132008c70a406388be008476f8ecf00c6012c75940a580420fd474f80991d45023601083f51b3602646d04083801200ec01c802107ea160c2c08cff1d0e3a0435c87c71cde020c3b0881f0aba07041fd813b1a79020e01c8cff07ea0084743803b1d021f1c73786b90012160c2c0808d0aba07041fd8d3d01060764430408d87ea00847438053104e1dac0c2408387ea200c25a8e7b0e0a117c0108e8700763a043e38e6f00a634f4041804b1cd1020e2c3858500aa1342029c009000200ec01c802107ea160c2c0808319fe3a1c7408cbb0d7202343e38e6f141a0704029855d1a7a076441340538b0616040e081df03d21574130881f0fa2200c02984b5022239ea046c083197600ec740803919fe00241fa84eb09ba34f40528e7a8107002401d83f50106023427384e10972334c76780a5a706088c04fc06100be1172046c0830012000401d8021011a3b7c669809f1aaa366c02080631d66029c1fd81df03d20594132409f804200ec76f845f07ea00fc0318eb3014e1dbc74f84a51b8207ac3eb876b10c6366a046c08300420fd4046803f0132336401083f5007e) (ReplayFast.packedGroup 6 0x3b9427390ba814b13ec05241499bba1cdc41a40bd817a427c105900e80bb41ec099829b1e6e063c807805d213e177410393f480bb0524826900f1e6e053485d805d24d6176c21f8f91006e42a20a4d07b068e04cc14d900f007a349c85d413989b259e4919834882131b2c19d86c52e4218c4114810906fa0a9424187fb065e111425e817305ae3494a3e41098d8a0a94084411b9df62dfa048d3f1211501ae09c811b00d608b410e8225067e0d0c1ad8091134e0efc1d483c12a72508433a867f0a2e15f40a48cb50a7a06a20a4c1b50afa14f40a481a9007a409a0a4c53d0352409c9f691028273046c03585eb0272345414b4139823617ac09c811b00d60a044d5833e827308741128d1505a1046e2f5811b29fa456477b80230263401484195ad2cb9046e01182b3053617ac80294fd22b2420cad68fb48233297c53e89b71b3a29ca07cc041184500fe01f803d29d501e6b6e85090de228a200bd26b0bc2454c2088011002a005c07c96ff0cde03ec17082db01fe17cc28c852d00f103fe9b980fa81f317842088519002e178493584af038603ac07c8e7712c6246c0e2915281f317dc257801f038617848a980150022003c72d843304fa5bf204bcf071e7e23f479540178bc2454c00a8097124a19c400b84792d49005e2f09153002a025c49284110ce2004493580170bd6328c1d682a128fa3ca425740978bc210443389153002a16fc552823f027214640ed4037831e096c02a807307e6106414d8037297e518c15d8aff06de1d843b484390e7a03e404b84d901fe056c099927920f103fe01b81530231025e0c780970976057409981cf20f241f483d929f03c103e60c7829b297e1d9c3d2836d068a1da439e803706de0f241ec8aff01f203fca3182b504e60c7c0a484bb02620574097811b039e1e843df83590dae0f920a4c0f70bfa136420884d9056a55dc2c9804f2b6e1a04269850d2bfa1e0ca1081491e2e06ec1a183ab04b20bdc1aa425da896169a129cded03f5089e93c8047801a146406a400d808e13e427896ff0c9211f41138253001a46ec00e80011279094eb7f80470c9211f49808ed50c3203ea023c0470a322d72023c51924d613c427c96ff01aa56f46ca86eb283a1fac02380110a7a0f6a10cc78109a905fe0bf8f0883eb332407d41e382f60ad20dec5d705d106d60118fbe8133055c2a980988337089c29b4183809208f478d41778206175ca6091a10ed2001c22c416b877e573c8f380d1125d048e1b088e8814f06d40b585ff0126048c02c85eb045205dc0de819b0516060c1608219014d060e21a85f90bd617fc17e847b17a6060cb58419b8bfe066c29941bd82ee17e42ff80930246016400e80010c8e0cac29141b58bf217fc049812300b200740008229043a05dc1b08e23033717e42f5801d000210d45e9852d2d620c140c1c053077e0b720bbc5f902d617fc049812300b217ac00e80010526239474982c3077e0e1c2e7416b8bfe024c09180590bd605940b5891702ee0a4c47283af077e0b9c19d41778bfe024c091805902d605942f585ff11563afc1df82950a6600649ca4123a2b23b449358c7c822f0a1c0c140e782f2090403e80e6815b57dc5658a13022e2bac056802302462af41b38e1d0f7e20cc4388ad4824757dc05680231596048cb16839928ea061a091c117015a16447998ad4822f284c08b85ff1546048c5708649015a00744e0824915aa12440bb83732aaa2bb20bbc177003a2704011882b106209b43d3872f06d2043c55e80db086a0ddc558869b158a4c3c1cc83e8824700744e08123142601f456a4177803a0f744e04123822e00744e080ad0916092401192070e561e142ff8aa302462af48e188d70046087410f836306c209cc93f8ab10c964a1421a82790c3624f2091c0230536024c50983691e59045e08b8ae10c922b2c00e89c1015a235c0118ad5092258b44658186822f17fc00e89c1015a2b2c5518ad50e02008c03f8db0815b2ba40568a13003a270456a807d0482008c28c851715ca05e408b80e715c217fc93c838502f60e5208fc94301f5039e24380e6822f00744e08023090212740738ae0815b2ba457580ad07da2b2c37f8a13023e1eec3a1836b04862b5408981e2815b2ba455180ad03c6045c18f8a1315d60fb456582430046048c55e83671c3a05dc3dd80250f3e18ec32093bf036a2ac2091cad5142605e4281825507da2b2c37f88d700460d841af822d02fe0a040bd8ab1071a2b8424f95bd0a32168c56385fd1b1d045e56a8aeb07da2b2c37f8a1311ae008c0918367157a06f428b8ab115ca05e42fb85fd0796045c1c68ae082472bac50983ed1596090c0118e1d0f7a21440918abd0a2e2b940bb8023004a23ac31d8ea1156105de5098aeb07da2b2c12180231c3a1eec3a1817915aa066c34a814d102210ec28c850515c649e42588c8a8247284c1f68acb004638743dd879f26ea078a056cae915462bac4e08ad5142601f424983ed1596090c37f80232db62af40918aed015a2ac4320881b0f461cbc13987bd06be4aac1938186815b2b2c011828106be0c7c1938ac5015a1ed447987b715c21e9c0bb830082472b2c46b8123015a17dc2fe88f30e6608fc57086551561078e28b8ae4814b017c030844281470f1c3fd401f803e047405191c30202070c32a80a5003a)) (q (ReplayFast.packedGroup 6 0x4aac07f81b129ae1ac43fd41ab8352056c0568251012e06740118a7d136e124c00d84a907da297c0228a7f11764da49bb928305e6295414182b705821a7c1ce87b50f6e1e9c9698669261e29e496f8565016a094a0d4c15b015a025c0ce802314fa26dc249801b09520fb452f851914ea011451488d9147649e441f9377061e3c5a0adc097033a008c53e89b70926006c25483ed14be008c0228a7f012e29f499481a902b6052451d41a98046011453f83a1012e29f424986df107106760ce81a180063d220cec3ed14be011453f809714fa008c539863f090a0c5c05683a1107105c60d88327225d058677d84a90035056e04b8a7d00464da413d8a548247011453f839d07422954056816f156903769418a3a808b0f04022896d14f21b3c3548a5503565ad42a1819d012e29f40918a5f0dfe008c1148047015a061c0c595411d1648e405a87bf14f61d4c28b851903ae29d4211814d09c501161e08045012e29f4534812314be008c30f82290c6e02b4b4b896301f6062c34d86a914aa061c69d80dd2c520adc5398641060228ea022c31d0c6e17dc022414b992628ea0a4c7bd10a21bfc9e84131891e29a2091c3b9012e008c8f591f51352005204bc097076a0fa404b40ff94be008c52a81870f6a08a453f409781fe146404b40ff94be29ec07f801d136e008c324866f14e6122c00d40ff803a26dc53484910be617e445d8023047e03ec4658a7f0a5a2954442839d253d025e2ff801d00f229a452f89b71176008c04b8a7b092258b425180a71476061c32588ca812f49e42ff801d012a29a452f88bb004617e42f9809714f214b407d86490cde072a04bc5ff003a025453488bb0046145c28c8a7724f229d404b8a7f0d3a029c05681ed27f24ca204bc51700b205ec08f866d2b6d0246240822680af234c6ab40478046005c018d2791da2011c018400d8902003406a404d802e008c00d85e3008e1042022c31d07820522016cc17092627b200ac4af0035002e022800b0092052c16d8011002a185c692942a802b011400582b50092052c16d805705e20b0c140829b002a17f43fd8a910cea005401185eb008a013402480130022003c68d8ded01f625bc33e852d0122145c9f782ef0262167c0168349044102462bb81a90405015e024814b05c20b6c00880fe801701240a582e1076a01240a582e1066e05c4024814b009a008c022800b10fe003cb6f917f27de04c416d8eb91ce200b600793ef0046011402695b727ae111c1a481f6801701240a582db056e0b841cc8023008a013401680150022003c0a68d1b1bda39b4adf83a9066e05840059083026242442c584e10121002e00594e30245002e02b800b0342056c4e78a2d00fa025a0d0ca3313a601f47838f2b07023cfa005ca09153e26ec03e83671dd23c1c7958f3f001626820adc15b0aae271c5918a2306ce1bec03e89691e0e3cac79f81a11a4d0586024814b05c20ea4adf8e6d001e00540088ded1a360b6c15b8023009a0534b818a2716822a845a38b2502c258240ad414b8bbe0114024814b036a003c00a80111bda346c0118045009a06ec02c887f2c922674233883f16822cc436886a7027106eeb2585df0bd6258c49d823f185e0b941f18348836b005400885df0046011402681b505360c34153887f2c9219c413e897f2b6d06d62ef8045009206d40a5c5ff056a17ac0a585df2c0e1c3407d41b5801e00540088ded1a36008c022804d009206d423386710c6a016451795b70a2e05ea0dac1bb107e06d415e90a3087a3cea0ddd64b0bbe0f0431a86310da20b5c4b184db0d52328c16641b594b62d2a0b0c04500920a84a7193b7066e0d84522415b8aae23ea0a5c3c105c205260848a24826b0e2c0a58b22814750ac16d85c50c9a028a099c0231e5904b67aa82c7189a121c5014121845202b205ec23d0812241c090408f937202044fb40698046006a01bd4810b4d006e01b9159213e01a404795b700360a6c6904069817a00dc018805d89de4fcc2df94fd27e201a42214037811e3cdc05e803109de3f0c00d908900ba134c28590a900aa063c8078037213e56dc4bd4037811e006c80780bd006213bc7e1908900ba134c28590a91e6e4c1c6df8f911ac200da018d0bb00620ae405e4031a13e42dc2738e1a803702f415c909f006202f426c900f0036023cadb88351f69006e2f4850b27e210b400d92250b6e19f444d80fa806300c47e191591c3500c60478f370062063c8444031829202f40478f37006204d439d815f026641ec3408267025a056c0b088351459058680780bd011e13c484f95b7106a45a20adc5e90a165ab42e784d710d211441344149811e3cdc01881350e76057c099907b217602f40ad850b09a613c40a4415ba01e023c2f0909f2b6e5a6a09ad0bb201e1d9c04788350b4d02f685d808f1e6e02f40ad900e817b1da43e680bd09b2023c79b900f0066176c09a840f213d04d62ed808f1e6e00cc3b388410ed21cf43b08803216a19dc05e84d909fa13e47e187b3216d02f685a808f1e6e42ec33b900f0066176c05e8fc3026a13940da87610ed21d9c401873d108225dc0b0964f0a3a07042a786b70af642da0dad00f2176023c79b815b80e2422205ed0b52176456484f84e11c35023ea0e808f017a3f0a047c003008a023c19a8093201e029485b829b213e) (q (ReplayFast.packedGroup 6 0x27c62a8c530dfa123c02294f71062214460780a313f623ac03b40a3813e3154629848f004603dc00a409f8bfe015e5a58c2f00ae019e040804480af2d2c04f80a3003a008c033801b03b625d40499279023e029c02b857d1049028e6298c2f00463154247801b095e01dc4708044813f2d2c049804500460fb4607836b1e59019e00e809e80c3486c1d181850869017e2ff80428097259c0f140438126000c0c382b326ee000ca678043009600040514043809606040018043094a533c06982512bd20984030806500be019c0d882d91a220be40c3c023095204b400d404b8006012c2ef81872e42581a0c3c093000600042fb8483080906060018b5d00460dc400d415582aa46d4719415b82b64ca2007c00f00320a2c15140a5814a4e0a0b9c3190372270a0b8c9d716f60c244f4416f8046061c59b416d859e0d0a0b3ccc92ad5056e9fc92ba822f0c9cb888d87022e0124471414b88e212a2015c02b050625820a4c6b501f504c61d48170825317fc1ca4123800605ca057c36b032502261de80ae80cf022403340a1801e0282020c0410445048611c818a810708b4041410584ce0eca079c01d1a95032e1f5921a818b008c4e4408b89220662041c21d08c9012e02583c1012617fc202404ba706024c2ff85df014a012c2fb88f88097012c16b406d83ea34bc07d401191de2cfa006c591020a004400e80830d4e022c534939f2ac200341b38e2d17710036008801d0b22150c08280cb0106022c0368ad5273e558461b802314d2035424085110f762044b268d95083203140a6800d096212fcb358c30801b003428040c5820a164406a84810022020c2a180cb00da022c534801d15aa4e7cab0964d0e8a114c6ca8023186e14443dd874301e65c4c61884bf0852003468d85008117041404186a70b22004400e854301165c6cab0408b8046004400e848f14fa020c08280c517960d9c0458011003a123c08280cb010603145e58a7d0e8620440a0801d08764ba428a8c5c818b1a9c716408380da004400e8083091e56e2041c08300db004400e80f30196164406a80eb020a150c24081b3049a048c229806d1b2a1bac26180c5011204a2079c5912c7d01b62c880d50902150c082801101d6048c065824d036601b4229801d024258f407941218902150c2c880d5020a004407581230196256c09041238eea1bac9604121849a06cc03680d508a603ce77e80cf19f9032e008801d020a164406a8481019606cc0798d950e8a114cb1f824d00da150c091851a818b03140904123896603ac0c083d5024103ce2c88543020a004406581b30dd652ac13f80f28243093417f821a81e7093406a80eb08ca12ca065c011003a02b496585531641004608285910a862d7400886a70c6a1b32008c591020a150c0988491187215542a880ad185e120406a800116ba04840d98649008e052400896c302464e5c23e821f01e6052c0fd895d00b217fc0654011890203540008b5d0242011c0a481b30c92004423e821f01e607ec0a58b2c802316cc0008121008e05240bd842b00b2393403981b32376008c0ad80110086529417f820106c6093c1cc804517720d44600415b9d963aaa0a4c64902ce05b40778e3d04de048c21584531df904c60828591042a2d7406a8543090228142a889fb02de011c000812113e6008c0a481b30c92000423e81310297087c567937d09860b54b5841498bd2048a098c64908fa087c07981fb089656da091d42d052104860d9864911a212fca57853b08a62bbc77e96ff0b4904162c88121020a085c00e8892824304c400e8123091e048463141318246124409089fe824730cc090c549024104162c88105091e483208cc7732cd10436249807d2de6084c11940df8df24f0206ec3430016596a04bd32907424d3c44140458046011453f80ff14f6052452f8097015a4e9c1d09238812f04c40228a7f0292297c08c80dd073a295415f8a3b021a03fc06f8a7b012e29f4b7c91fb062e26da08cc10d0292297c07f8a7b004604c494f410d808a29fc08686bf01fe29ec44281b30a8627640a5410d81ba052452f80ff14f6011453f809714fa04344db8119073a067452a80b5057e141c51d411981fe025c08c810d8262008c0a48a5f01fe29ec0228a7f0aa229d4091962c81bb03fc0a480df14be29ec04b8a7d004604340ad81a9033a4a943de88510cca04c453980dd2cd106a60ad80ff0292037c52f8a7b012e29f4011885314e604c479380dd8c8203720cec04514fe03fc53d855114ea150c1cc961082b70c5c30f810d02960e6416f414b81fe025c08cc9b714fa052452f823114f504360a48a5f01fe025c53e804514fe1bdc05a814b019e26dc4d48119021a4b8c06e410d816a052c0228a7f012e29f40678119136e03fc53d86bf021a037208cc9b7029203fc53d804514fe025c53e802314e604649a686bf23d9052e05a80ff0292037c52f8a7b008a29fc04b8a7d0046052c5398af50c7e214c91496690aa226dc0918a74829702d407f8a7b012e29f49418a3b0a0e033c4db4149a76e0522098c0ff14f6025c0988a7c829303fc53d809714fa26dc0a483a7029505261da80ff012e26a453d804514fe295492980ad094210740db82b706e903fe53483ed033a26dc0ad80ad035206ac51d8a5f012e29f40a48a5f048e025c53e88bb0046) (ReplayFast.packedGroup 6 0x2a5c0bf83611cbe0c7c770406b804a004c18b801d01d2009400493b7003a0c5c05d8d0b083e4bcca6f8012804b008c0098481004a0f7c01280090176070c9bb82730046004c00e93b7118e0c5c50c8481115e166441787770562011404080c4804b002405d81c30caa4b640118013276e0c5c50c8017000612040358077004901ae1b583e11d1d00969db8c1880130024035802480ef2f8405680990089009603b80e3276e0094009831701762864457864109022bca03bc009062e02ec9db8a19004a0a6c0098017000612045578b8b146e0da45b3809900ee2dd204cd325105a212c3a685550131038e004831701764edc50c80250536004c00b80030902007418380fd1462079c07b8369264a2d9c416874d109601dc5ba8099873e10740db869f03461a5c924920b0c4602d444184e9280101de19385332b05002618b80bb276e009414d8013003a03cc004806301ee4ab408985550aa63092004c0f3062e02ec9db8a190026009437e829b090200742cc883110a2002418881e700ee0a72004c0130902009437e831701764edc50c859910622144079914b022601dc0718c0b16fa301409e86410132499cab281c90426002203bc6fd1a0228dc03b8081267104f624086fd017628642cc883110a220bc3a1914b018a340451b94a916cd03ce18b80bb276e2864012829b0026120400e80f301ee04f40aa814114ce265c520415587be302a0a0c8e11bc22e2a09ec3170279044e5078aaf11c22b2207bc0fd0aaa079a079c31701764edc50c8013004a1bf414d8481003a1664417874301ee0c4451880f3053903de0098481004a1bf418b80bb276e28642cc88370f8220c4428921701ee28dc68080e281ef004c24080250dfa0c5c05d93b71432166441b87c1242e20bc3a180c501e723840898515170903a61b58b1b14350096074811d043a004c00e93b7118e0c5c05d8a1905361204079859b105e1d0c07b836306ca0094a548bdd176a381456040f79cee258c96385df114d03ce00e8c4515ba29bc604836b1c0903a614d80bb003a39dc00f80af183e101c0cd81c2815f000c43f4025803a286c54b8e0514c9004e9db80bb182a004c05d802516a101ae1b58044804b01ac188831701762864240804506d6009461a80af132e09cc9bb8b98804b01ac18b804506d60c4405d8a190902312c31f802480170a0c005406f862e02b2009c003003e0ad4abb85f70bfa02ec005801900de004c13e80f280270a841d48003056a002c0378283003e17f405d801d00260b6ca0f97008027007c05d8f20801702cc001801f056a55dc2fb85fd062e005c05d829905c603a4490800b00260cc419f8169027e332c03b852d0aee008c1a4400b802e000c11589190016013a059c003056a55dc2fe80170176007414380b280d7005c05d8003003a26946438c2701ee0ad40359637050e17f4059c17f06c20a241948919299a041416483bd016501ae00180bb003a309c18b8b0107420ad4139801f15262694a8787bb0f7e1edc3cf87530f4e01ac0a08bdb277e31fc0aa81f517f905560d188830a2a027a0a0d725030a0d8207bc0bb003a321c613831716020e845498a1916a60daca8787b70f4e03dc5d080bb003a2a4c62080810176007418b8b0100063d141d48bfd263a0adc00f92a681ef007418b80bb1602321c5498b5306d6543c3dc884b0f6e1e9c3df87df0ea61eec3a180f702aa320c6208081022631fc0a08bdb132645fc0c2ce2b17f904f62aa80ac816712b4059410591c60614027410182020074b2680fb00061fdc051939f017608a4082971d0d52120410c4105ac9a098c2f5811f047d040614d800310fe007409e40e586ce2dca071ca71142229747028a6c8177000c05d95770202145c2fe85f7002e008c2ce80fb0a3214b404f8423069102ee07183ed008e127c4748517008a008c05d80e5000600742ce851917fe027c2698a1f010206345a98b3316922c345a686ff0719038e05d80e507da127c0018481003a008c02280e317f22cca071c243020a2d4c5cd8c4d0102038c6f4851718b9041612180231c3a1ef4428810511d62c32082c023132e2a3c5c840bb89020fb405d80e5053a2e3424f8c2d0c86041430f8c01003a30dc1708317073220e40564105803a30dc6008045048659a41cc82a081cb02ec12a80e48177008c05d811504aa00744ce80170b3a145c28c83cf0692015a05dc003019a033c08a8255056a040428c80bb01ba0cfc1d48279020904de09b867a830f2464150409b81364d94a5c4185801627c20c0d35b239611820b8c17116ea27940b88be682df134c19d4027804e29c201fc03f1f6104f62f58601023f177c18e811f12c608a4b5a910107820e441a1833b027a1264963800b1245047e08f834e82b746648c5411f8cde0074000811e82ab1a7437d8243034a0e842a7815b11ce05bc0aa81d682df056c290851f07ed009e52e802714a50586adb816e8023004400e8b5681471a9435187fa813f30bc02280470302303c05189fb013e315424980570536008c0c2816104ae2f120c2c181181e028c4fd807d013e31543998b928147027c62a8185090a311c0d080a2830b06140c08c0f030e315c18b818b874202b20c3c05712ea0bd20c2c181181e01141218077013e06bc62a418187da028e04f8c550046314c2478015276e)))) (q (q (ReplayFast.packedGroup 6 0x3032035c04700b1003e01180030bfe0384599804500263054124802301263004248800118321be403580df1b6223a44188c0d008e1cbc08780db16fe003c32a80a100b20eec036880708324c52036c023014e074c0368f3a8143300460a8c17010206249cb40018782000202bc13922b20012000c0570786000408486d080af08a401184a707d25a5c07d86a90d4e037436a8115018e16cc2f08d2f06760d0c194812300ae145c2ce859f04ee058202bd5fd045233a441480a106c64b1c64880571229031e01184a701ba1b54b4b80fb0d4e39dc4ce96ad0006167400d80e9018e039206ec22900d2146406e41158ada000a068c0d10495044e0268210820b01348cd410184820652070c0e10025022e279820880d701f4045406580ca01aa07cc04d0809015e02b961f046901a60268068819f0d2404f40418a4a35a43ca85c50a1a52d476a8431088900fe07c8041007d01a6067808100d10056277809e8007000c00a40fd8006578a052c00302e1028e00180a4805b000c01640018002028a07bc00102cd03ce001814a81df000c6a6408f8006023a076c00104f903ae000816a8157000405540e980020792072c0030259038e001817281ab000c25e40d38006277a067c00316b9033600080ee8197000c1fd40c7800211da03cc00300f103160018e50818700044c140bf80060ff205ec00325c102be00087fa811b000caf4406b80064e0a031c00301a5015e00182588057000c4e640258006277200fc0031371007600184a88027000c4f6400180060002006c15b0dd100268419009055a3cc2001d3b7001a007401580af2ac20114023805700060d9c00f4003a76e02bc01580d5004a02b402280eb003a58fcab0802300060024035851b013e109c03185bb0796004c08f887f16a101ae26c8515008e4edc0068023000656b4035858a80c716ec5f5402580060f5a006c0af0056008c0128063186a0034488406380560074b1f956114d20dac17a8b56804b00ac057801d004a58fcab08a69018e0334046806306ce24bc5dc4063811a0094935829b0046018c26c8e10811b00ac057801d004a033cab08a69004600441b5808c80c700940678023015e018c0cb40af804a02bc12a800300124bec0638475030102be05782550006002405f830d017902be057840b017b000c7a4801d03f200aa05dc00928a502ce0118f2e813309440d98565077e07fc0fe81ad07e20f1200acb5d0029020600484ae80af009402b80c7019a11d202bc025003a4edc06380cf019a0a8c4408963023e09cc01580230006007402280ad010a048404085190a2e134cb19805702f6354a040c0112ac202041b5884e804f009c508404f8baa1fb4424804e812b00742ff809480bf017c0494077809a19ca037c59d00350136319862f009a17fc0498059019617ac1d8847b0eba4a12036c52b0af101ae0bd896710fd00de2ed8036809f00248aa965f231900ae0048068804b0024092401f84ea123c5e540138782069c0df400982020022005d6270cc5002600580090542031c06681a705b2047408a837d0176070c205801f068608f405e8183005607cc6dc4009862e02b400e883f276e00240278317017628640128013090201ac54e961d162203f40f7406b8012013c9db8b3d0016009400980030902049c588806d06fa003c0bf83610652061a027c0130902155402783a100464a7a027c009276e2cca005c04f062e02ec1da8a1907520024009848100162cf4591828d153d002e027831701760ed450c80130006120415a800b00d601bc557828d171501be1da8013004a1204320806f14ce008c122406f80d60c5c05d83b51432004c240828d015901ae1da83a917c1013e18b80bb076a28641d48399004a004c001848100d601bc7028555253e0c2c142804f01660ad40058a3506ce2d92027c48100260e64035806f0aaa4a7c18b80bb076a2864142802506160d3470283a90012005c0018b07026a003c0bf83612aa60ca419b8919009e04145e789252c4501ae1cc80250012004c18b8003090201ac55582b50016049c55b406d8a6a5392035c399004a004c001848100d601b405982b5024e002c0728a4080db0e6403583a9076a004c0128009002e02ec0018481120214d45978d9101fa003c0bf955306c20c7c19483372af2246402782b7179e249416d406b8026120494e85530012005c0f540258012004c18b80bb090200745a993b7143200940358399075202cc03b806d152e172c5ee4077840a5392036c01d1c0a155414291ee80d7002400e8b5300060a8408a811d019a031c0d382d9056a17ac03580ed022e2bec0a2833a80d7002400e8b530542031c00182b5034e0b640ee837d016601b2012c013003a00245a993b7062e02ec50c848118562b4c061828517ce0ea400182a1034e0b6408e80b501da004c00e93b7118e120415a811706f2067c0a296d503a9002600983170006120400e8009276e00940358c2b14ca2b4c992882f10561e7c3d3807701322f9c1d482bf045e535418f832704e60d4c5da4099883a586c93d81b680ef4edc4cd801d06ca003c0bf83611cbe0c7c9e38be680d702640128013003a00249db88c7062e02ec50c8003090201ac2cc929d10561e9c03b4099804a00249db83170176007497994fb25b101de9db899b003a0d941b5800f1436) (ReplayFast.packedGroup 6 0x30e4b67803324c60ab45d286b9131501b602f801922b2022c28c80ce801b45646cc800d1ae101ae8099509214501960a9875a80c7035c385405d8482097c40c402d805a006a02bc07500a5013e0118030807b1ae401e825d0b5e0c82024c18f008900d62c880298046000a010c24307ce1eec3a180a8803f08a461c82290046012430f802100e6007c1df82b52b9e0b64187816c8043007c14d85190046011402f8031026600d4027804d004200a2027d2c5005100d60118519076e08a4612836717b200d4024c0f9009900d630f80ea80533cfc79884e723a1008601181c1260e3c1c77485d7058a06f41358f351e4a52242098020803f0edc114809300c600a402e81330a6a015c01a8a67003e1bfc46c824701321cd45208a850092013c9418655057e052202bc229076e024c031802900ba04cc29a8023006214641b58c250132013c28b859d099e015a031c2291871017603f808e8063011400c801b0062024402e403180323cfc77880311e6213b46db8f0680c33cfc77891751e61017621e8fc1031e420a00bc0170149016e00b8b5280b3005c0714055802e034a027c0171339012600b8e768087005c5d84041802e2e6a01ac017152d00ce79f86b91e7500b600b8080803b036c06b94b68007005c0014019a2b200ec011803303b2008c8ac803b003200740199017009a00b435c80d5202500b60268f0720123ffc01a95dc803b0064011803b22b200b400e803b00460064167802d06ba1b548ac8264805b0064167803b004601348ac80bf00663c1c804802d201a00d430381d9230d006601d80230036456400c8f831e0e076422d403b800203e2019c01b0066005c021800c8067429cb2e843d086e3cfc03290ae803b0114024801d03e20cdc06580632bde1e641da91f9001e0d2401d836b1ec1007602491e701fa0b64019801d0036010400b80e4803b005c00e8049006601060b280cc8067005c02480c50452021400781df03d201140a68409046a22ac13081750a5e0ad44748142803300640268f951e7e45648538033003610f40208fb480673cfc0198041855a4242019d159214e5a647b08fb50ed6366404583490b3a016c02790b280334564006c04d00323cc4019804121461ae40068d2d2139003602680190082428c35c8f31006600ec2e9800d20c201547c692b90b5e2c1202ac09f069204fc16780490c3a02c405e80ab02de07a4061840d072d01060208051802e02ea020c04d00323cc40208f8d04e21d9c42087690e4e1c743b0812b0a86174c0a6801b0206478ca3c9193000e0144adb805d214219dc17083370012420c83c8d6b026e064447d868880a33e34798801b001205da020c033009a174c0e880bf00364274303918b1a061d843b287d1108e478484982cf066e4184a238485091a118cb09909b08aa412a00cc0510032074400d8db72cba1384adb843d00ba3ce200cc01700a200ec0268db709c20154b2e8059008210f400c801a80833ce40208f3480b30d04315806e80ab3e4cb2e8ee9087201747c740518076027c27383491e76597421e87f10116006a01dc4d909fa13ec27980511b6e01342e98f312146428401986b90cee1a34430876b0075014627984fb09fa136402685d301260a6c77290a321421ae433b94710d19013600b803700863cf201bc04d006e3512026c04d214a00de8ac8036809b01cc01b8401087a568c00d808b218e42fc2709015006a431c2ec840f0f9e1dac038908e806f017c79e908f202a0ab40268fc9218e00dc15c90be809b005c026908f00be3cf47e490a52b4610f400d9015020e42fc2a0850b000603cc23785a10a3208da026d08f202a017c79e82ad1f92063c86393cf013a13940288055217e4fc485640198b3a000a00bc095004601342ff80791e7a006479a8607002e196478382c51a05006604a806b00b2006423485ff020a307a00cc059025211b42f5864900324a1405885f901d9006602c85eb0c92005c2ff804d258e006407685b52855016600b804d0a7d014e06c810e802f17fc0498016805b405480386bb202d005e02980770bf217fc375864b00c249ac02c401380463cc2007c045002600145998241014e3004000802d182e02141898b7f01e2004c01180a7182230040738c0d048200b460b800516660004042831316fe195407a847d100e005c002802d0026008c0538c111802039c6068241182e2ccc000808506262dfc32a937712c6003c20a8f12801f00140098b3300f6024c01180a7182230040738c0d005a090460b8001010a0c4c5bf8655001e03ec8ff85190a5614c450f809e805b3004009800f0046029c60880e700d900166008013000230640538c110046011412081790bfe305c0168085011a2ebc1e68699000a2dfc06d864102fa1cac3c281110192051c175819f0d362f8415b9604800b023400780130046029c608804501ce303406380dd02f6201c32a8089272e0a0c07a80230f2614c429585190b42027c177800481bb004c01180a7182201140738c0d0caa03ea063c0130046029c608804501ce0fba046c0130046029c608804501ce303408d9499002600040078023014e304402285ff010a00b460b817901b605f4080872b0e621e1442a82eb05da4e1c15b82730c3e146415a809f011a055c16f83bf0159029e28b800e8143146404f406d8226)) (q (ReplayFast.packedGroup 5 0x2602f804e800f017c00482ab055204ca001c023000e000c034805f1b6e597478b8030800f004c011908300923f02001cd3500be0e943b487cd0006008c0048db700c20ab44814003800e017c6db965d0046000c01840079a6a0e9400987690e4e001c00b802315523bcc5d281771f82006c0c7808700073c5c00140179a6a0e943b487270026001c02f80230006429c7e080310b3a00f40354007806e43ac7f18fa5031e00bc00381628027017c0094011876a0f04013400b9432010c02a8059050a005a002c00507da008c008802c800b011402d800f0486002c011802b000a070428c801f00324aac02d8b3f013e23b447884930075006659f800f0056008c02d86ff008a124c00c8093008a003c1b3800500022c5c73f80471b0e397c068852e803f002c00f8004803301f4010400580022d5402d802b000a124c59f4005807200d4056802b004a008c02d800f008a090c95587bf238202e447888ed0f6e1e9c398800505c61bfc0008093167e01e400c80b300a6083c4b483a9029e026c9d140358016000401a4039801e01141218023004a016c0058001023200d652d80a0804b003c0c5800116a900160158001008a00140128b550046003c1d08a9d01b6016c32086ff07f203bc24980390f46267c54d402580b60114011802b000a036c007824325561efc3988b3f0033124c0be400b801e000402d8b5100562d5400c92e511d202b40058e7f0461002e098800a8033003c02d802b11be2d42005c01916a1001601a83ed00162c340128004806b00d45cc4025806a01040128065171a015c5cc403b8f7e1cc43dd8743062a091c02e803b0219015e07f80630082009418a80570dfe5b6c0378b770f6a1efc398806c80df002c0378b0c80db0104012831500fa1bfc031851917265b6c123805700162c340be810b00a6035c036805d0e861eec3da8b7700df03dc5b5406d838205640a880c10e3e243c489870280cb124c5c64063973202b428c8b93008a01040128315048e015c11d8157012e21d43dd820d03460d9c3a18b7710325c945b4405780022e7201dc18f02a20564087810b00a6018a005c29b001500ce0068342801700a41f68b0d0046003c0128029171a002c00f8041008a0dac086400b80822c340128b8d0052000400782470046124c4878b9d122602b41d0800b0a8a124c03f82470dfe4ca41d086230c42155c3df87b9107247043a9873110961b7c31e80b70172015c08786c1041e1a1403281d6804f0cfc18f8343004636ec1d480268033016c0158c9316190036011800d0032000a006c03b001a000a00cc59d01460062006c05f009a4564000806d001a) (q (ReplayFast.packedGroup 3 0xc802400b8006405a004c0032021001e03380048007003419f80470066003400182d50012002cb2e8006801700140048fb500be0ad401f8d3512161da438e805f004620347e090a71e6247640c7809d213610fc2c9400980be00fc004800700460134018885b00a21da4b3c94608013002c00480510046017c01f8d3512161da43e6804d2cf221b2005c00507820ed41df83a900121204028801309b259e439f868109a6020ca10872300aa01642ab85170015004e001800900a212040b68d35016a008c02f803f12161da439e87610ef201347e0906121063cc46f990a3031e057c0ae849b039a071c097801d0275) (ReplayFast.packedGroup 2 0x1a000c00095f7001e008c002801306860dac00840038002008c0038093002d0006006801d004600640008c39008e006c005960d09da19d433b80af00120bec026801500050076014805f008e145c02580230039000e0019262803b000c6b8401b8006402200cc0031f59005e0018f068027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34106 : (runProg 6 (evenMask 217) (s34106,get4 s34106 0) p34106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h76 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u116 (R u108 Z3105 108) 116) 124)
  have u122 := (R u124 (R u116 (R u108 Z3111 108) 116) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R (R Z7190 u82 82) u92 92),(R u1 Z3 1)⟩,⟨Z722,(R (R Z4872 u38 38) u102 102),Z722,Z722⟩,⟨Z1712,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1712,Z1712⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6371 u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z161,(R (R Z3939 u38 38) u102 102),(R (R Z7501 u88 88) u92 92),Z161⟩,⟨Z948,(R Z5030 u76 76),Z948,Z948⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z6555,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z365,Z4250,(R (R Z7677 u92 92) u122 122),Z365⟩,⟨Z1181,Z5187,Z1181,Z1181⟩,⟨(R Z2187 u122 122),Z6064,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3274 63),(R Z6747 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4606 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,Z5456,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3524,(R Z6900 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R (R Z7230 u82 82) u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),(R Z4924 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z5734,Z1787,Z1787⟩,⟨Z2755,Z6410,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R Z7525 u88 88),(R u65 Z221 65)⟩,⟨Z973,(R Z5063 u100 100),Z973,Z973⟩,⟨Z2066,(R Z5963 u82 82),Z2066,Z2066⟩,⟨(R u63 Z3140 63),Z6588,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4368,(R Z7786 u122 122),(R Z400 u88 88)⟩,⟨Z1247,Z5246,Z1247,Z1247⟩,⟨Z2318,(R Z6098 u122 122),Z2318,Z2318⟩,⟨Z3373,Z6775,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z619 15),Z4698,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,Z5503,Z1516,Z1516⟩,⟨(R u108 Z2498 108),(R Z6227 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3578,(R (R Z6981 u92 92) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R Z7279 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z763 15),(R Z4965 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1841 u52 52),(R Z5783 u100 100),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u63 Z2815 63),(R Z6454 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4092 u76 76),(R (R Z7556 u88 88) u122 122),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),Z5124,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2115,Z5995,Z2115,Z2115⟩,⟨Z3200,Z6632,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5270 u100 100),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2347,Z6134,Z2347,Z2347⟩,⟨Z3432,Z6810,Z3432,Z3432⟩⟩,⟨⟨Z671,(R (R Z4759 u38 38) u102 102),Z671,Z671⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5616 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2532 113),Z6279,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3619,(R Z7085 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7401 u88 88),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5005 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z5807 u38 38) u102 102),Z1977,Z1977⟩,⟨(R Z2881 u52 52),Z6495,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z318 15),Z4196,(R Z7643 u92 92),(R u15 Z318 15)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5157 u38 38) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2144,Z6031,Z2144,Z2144⟩,⟨(R u63 Z3239 63),(R Z6698 u122 122),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4564 u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5309,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2375,(R Z6168 u122 122),Z2375,Z2375⟩,⟨Z3488,Z6842,Z3488,Z3488⟩⟩,⟨⟨Z704,(R (R Z4829 u38 38) u102 102),Z704,Z704⟩,⟨Z1627,(R (R Z5654 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6336,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3660,Z7133,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3704,(R (R Z7205 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R Z4904 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1734 u38 38),(R Z5714 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6379 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z173,Z3992,(R (R Z7505 u88 88) u92 92),Z173⟩,⟨Z952,(R Z5039 u76 76),Z952,Z952⟩,⟨Z2038,Z5875,Z2038,Z2038⟩,⟨(R (R Z2987 u26 26) u60 60),Z6564,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z375,Z4324,(R Z7696 u122 122),Z375⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨(R Z2214 u44 44),Z6071,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,(R Z6751 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4618 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,Z5461,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3542,(R Z6934 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R Z7236 u82 82) u92 92),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,Z5749,Z1809,Z1809⟩,⟨(R (R Z2777 u22 22) u38 38),Z6422,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R Z7532 u88 88),(R u65 Z232 65)⟩,⟨Z981,Z5070,Z981,Z981⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5974 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3154 127),(R Z6599 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4436 u38 38) u102 102),Z7828,(R Z404 u88 88)⟩,⟨(R u90 Z1264 90),Z5253,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2328,(R Z6103 u82 82),Z2328,Z2328⟩,⟨Z3380,(R Z6792 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z632 15),Z4718,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5591,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2511 49),(R Z6238 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3591,Z7018,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R (R Z7308 u88 88) u92 92),(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R Z4984 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6460 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4110 u76 76),(R (R Z7577 u92 92) u122 122),(R u86 Z281 86)⟩,⟨(R u86 Z1059 86),(R Z5138 u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2122,Z6003,Z2122,Z2122⟩,⟨Z3213,(R Z6650 u122 122),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z452 65),Z4504,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,(R (R Z5277 u38 38) u102 102),Z1344,Z1344⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨Z3439,(R Z6820 u92 92),Z3439,Z3439⟩⟩,⟨⟨Z679,Z4773,Z679,Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5621 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6290 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3635,(R Z7093 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7424 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2004,(R (R Z5813 u38 38) u102 102),Z2004,Z2004⟩,⟨(R Z2885 u52 52),Z6535,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4210,(R Z7648 u92 92),(R u79 Z334 79)⟩,⟨Z1135,(R (R Z5161 u38 38) u102 102),Z1135,Z1135⟩,⟨Z2154,(R Z6036 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3247 63),(R Z6717 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4576 u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1402,(R Z5433 u100 100),Z1402,Z1402⟩,⟨Z2381,(R Z6174 u82 82),Z2381,Z2381⟩,⟨Z3495,Z6849,Z3495,Z3495⟩⟩,⟨⟨Z708,Z4846,Z708,Z708⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z5663 u38 38) u100 100) u102 102),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6348 u122 122),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3666,(R Z7151 u122 122),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z7209 u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z734 15),(R (R Z4911 u76 76) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5719 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),(R Z6388 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4004,(R (R (R Z7511 u88 88) u92 92) u122 122),(R Z190 u100 100)⟩,⟨Z964,(R Z5050 u76 76),Z964,Z964⟩,⟨Z2048,(R Z5951 u122 122),Z2048,Z2048⟩,⟨(R u63 Z3030 63),Z6571,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z379,(R (R Z4334 u38 38) u102 102),Z7737,Z379⟩,⟨Z1200,Z5221,Z1200,Z1200⟩,⟨(R Z2241 u123 123),Z6078,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3325,(R Z6755 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z582,Z4640,Z582,Z582⟩,⟨Z1495,(R (R Z5473 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2454,(R Z6208 u82 82),Z2454,Z2454⟩,⟨Z3551,(R Z6952 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7248 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R Z4934 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2788 86),Z6434,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4056 u76 76),(R Z7539 u88 88),(R u65 Z239 65)⟩,⟨(R Z995 u52 52),(R (R Z5093 u38 38) u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2083,(R Z5982 u92 92),Z2083,Z2083⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4458,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1271 90),(R Z5258 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2338,(R Z6114 u88 88),Z2338,Z2338⟩,⟨Z3397,(R Z6796 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),(R Z4734 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),Z5601,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3602,(R Z7043 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7331 u122 122),Z88⟩,⟨(R u79 Z788 79),(R Z4991 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,(R (R Z5797 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6472 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4140,(R Z7611 u122 122),(R u86 Z290 86)⟩,⟨(R u86 Z1111 86),Z5144,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2131,Z6014,Z2131,Z2131⟩,⟨(R (R Z3226 u122 122) u128 128),Z6660,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨Z463,(R (R Z4520 u38 38) u102 102),Z463,Z463⟩,⟨Z1361,(R (R Z5281 u38 38) u102 102),Z1361,Z1361⟩,⟨Z2360,Z6147,Z2360,Z2360⟩,⟨Z3455,(R Z6825 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z689,Z4780,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5628,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z6295 u88 88),Z2541,Z2541⟩,⟨Z3642,(R Z7108 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z7455,Z139⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5020 u76 76) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2010,Z5836,Z2010,Z2010⟩,⟨(R u116 Z2897 116),Z6540,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4219 u38 38) u102 102),(R Z7653 u92 92),(R u79 Z343 79)⟩,⟨Z1167,Z5168,Z1167,Z1167⟩,⟨(R u108 Z2164 108),(R Z6046 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3260 127),(R Z6734 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4590 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1447,Z5440,Z1447,Z1447⟩,⟨Z2393,(R Z6182 u82 82),Z2393,Z2393⟩,⟨Z3501,Z6865,Z3501,Z3501⟩⟩,⟨⟨Z714,Z4858,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5674 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6358 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3683,(R Z7169 u122 122),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R Z7226 u82 82) u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R Z4917 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5724 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z6399 u88 88) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,(R (R Z4014 u38 38) u102 102),(R (R Z7521 u88 88) u122 122),Z194⟩,⟨Z969,Z5058,Z969,Z969⟩,⟨(R Z2052 u38 38),Z5959,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z390,Z4344,(R Z7758 u122 122),Z390⟩,⟨(R Z1204 u22 22),Z5239,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6087,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3345,(R Z6762 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R Z589 u44 44),Z4680,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,(R (R Z5477 u38 38) u102 102),Z1500,Z1500⟩,⟨Z2478,(R Z6218 u82 82),Z2478,Z2478⟩,⟨Z3560,(R Z6972 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7255 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z759 15),(R (R Z4956 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1822,Z1822⟩,⟨(R Z2800 u102 102),(R Z6447 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z258,(R (R Z4084 u76 76) u100 100),(R Z7550 u88 88),Z258⟩,⟨Z1037,Z5116,Z1037,Z1037⟩,⟨Z2107,Z5990,Z2107,Z2107⟩,⟨Z3194,Z6624,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4478 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5264,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2342,(R Z6124 u92 92),Z2342,Z2342⟩,⟨Z3415,(R Z6800 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z658 79),(R Z4750 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),Z6267,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3615,(R Z7067 u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R Z7336 u92 92),(R u1 Z102 1)⟩,⟨(R Z810 u76 76),(R Z4999 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1919 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R (R Z6490 u92 92) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z4172,(R Z7622 u122 122),(R u15 Z305 15)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5150 u100 100),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2136,Z6023,Z2136,Z2136⟩,⟨(R u63 Z3234 63),(R Z6671 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z474,Z4544,Z474,Z474⟩,⟨Z1367,Z5289,Z1367,Z1367⟩,⟨(R Z2369 u38 38),Z6163,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3463,Z6830,Z3463,Z3463⟩⟩,⟨⟨Z695,Z4802,Z695,Z695⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6311,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3652,(R (R Z7117 u92 92) u122 122),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z156,Z3884,(R Z7491 u88 88),Z156⟩,⟨Z938,(R (R (R Z5024 u38 38) u76 76) u102 102),Z938,Z938⟩,⟨Z2025,Z5847,Z2025,Z2025⟩,⟨(R u49 Z2921 49),Z6546,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z4232,(R Z7660 u92 92),Z354⟩,⟨(R Z1176 u88 88),Z5175,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2173 108),(R Z6055 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3267 63),Z6741,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4598 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1468,Z5447,Z1468,Z1468⟩,⟨(R Z2398 u102 102),(R Z6190 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3517,(R Z6883 u122 122),Z3517,Z3517⟩⟩,⟨⟨Z718,(R (R Z4868 u38 38) u102 102),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5679 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6364 u88 88),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3689,(R Z7178 u82 82),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z7195 u82 82),(R u1 Z4 1)⟩,⟨Z723,(R (R Z4873 u38 38) u102 102),Z723,Z723⟩,⟨Z1726,(R Z5709 u100 100),Z1726,Z1726⟩,⟨Z2700,(R Z6374 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z162,(R Z3976 u76 76),(R (R Z7502 u88 88) u92 92),Z162⟩,⟨Z949,(R Z5033 u76 76),Z949,Z949⟩,⟨Z2035,Z5863,Z2035,Z2035⟩,⟨(R (R Z2961 u122 122) u123 123),Z6556,(R (R Z2961 u122 122) u123 123),(R (R Z2961 u122 122) u123 123)⟩⟩,⟨⟨Z366,Z4252,(R (R Z7684 u92 92) u122 122),Z366⟩,⟨Z1187,Z5189,Z1187,Z1187⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨Z3317,(R Z6748 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4608 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,Z5457,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3525,(R (R Z6903 u82 82) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R (R Z7231 u82 82) u92 92),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),(R Z4925 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,Z5735,Z1788,Z1788⟩,⟨Z2764,Z6412,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z4034,(R Z7527 u88 88),(R u65 Z225 65)⟩,⟨Z975,(R (R Z5064 u38 38) u102 102),Z975,Z975⟩,⟨Z2076,(R Z5964 u82 82),Z2076,Z2076⟩,⟨(R u127 Z3151 127),Z6595,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z401,Z4424,(R Z7793 u122 122),Z401⟩,⟨(R Z1259 u26 26),Z5247,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,(R Z6099 u122 122),Z2319,Z2319⟩,⟨Z3375,(R Z6778 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),Z4700,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5507,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2504 u128 128),(R (R Z6230 u82 82) u122 122),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3582,Z6995,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R (R Z7282 u82 82) u122 122),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R Z4979 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5785 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z2826 63),(R Z6455 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4095 u76 76),(R Z7562 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),(R Z5128 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2116,Z5996,Z2116,Z2116⟩,⟨Z3201,Z6638,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),Z4498,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R Z5273 u100 100),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2348,Z6135,Z2348,Z2348⟩,⟨Z3434,(R Z6817 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z676,Z4765,Z676,Z676⟩,⟨(R u90 Z1545 90),(R (R Z5617 u38 38) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),Z6280,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3620,(R Z7088 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7404 u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5008 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,(R (R Z5808 u38 38) u102 102),Z1978,Z1978⟩,⟨(R Z2882 u52 52),Z6496,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4202,(R Z7644 u92 92),(R u15 Z320 15)⟩,⟨Z1129,(R (R Z5158 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2145,Z6032,Z2145,Z2145⟩,⟨(R u63 Z3241 63),(R Z6700 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4568 u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5311,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2377,(R Z6170 u82 82),Z2377,Z2377⟩,⟨Z3489,Z6844,Z3489,Z3489⟩⟩,⟨⟨Z705,Z4831,Z705,Z705⟩,⟨Z1629,Z5658,Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z6343,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3661,Z7135,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R (R Z7206 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R Z4906 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1735 u38 38),(R Z5716 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6380 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z179,Z3998,(R (R Z7506 u88 88) u92 92),Z179⟩,⟨Z960,(R Z5041 u76 76),Z960,Z960⟩,⟨Z2039,Z5915,Z2039,Z2039⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6566 u122 122),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z376,Z4328,(R Z7717 u122 122),Z376⟩,⟨Z1191,(R Z5212 u100 100),Z1191,Z1191⟩,⟨(R u108 Z2217 108),Z6072,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3321,(R (R Z6752 u82 82) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z568,Z4634,Z568,Z568⟩,⟨Z1491,Z5463,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3546,(R (R Z6947 u88 88) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R (R (R Z7237 u82 82) u92 92) u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),(R Z4929 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,Z5751,Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),Z6423,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z4046,(R Z7535 u88 88),(R u65 Z233 65)⟩,⟨Z982,Z5072,Z982,Z982⟩,⟨(R Z2080 u102 102),(R Z5975 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3162 127),(R Z6600 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4440,(R Z7829 u122 122),(R Z405 u88 88)⟩,⟨(R u90 Z1265 90),Z5254,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2329,(R Z6104 u82 82),Z2329,Z2329⟩,⟨Z3392,(R Z6793 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),Z4720,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5595,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),Z6242,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3593,(R Z7026 u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7310 u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z768 15),(R Z4987 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R (R Z5792 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6462 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,(R Z4112 u76 76),(R Z7587 u122 122),Z284⟩,⟨Z1063,(R (R Z5139 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2125,Z6006,Z2125,Z2125⟩,⟨Z3223,(R Z6652 u122 122),Z3223,Z3223⟩⟩,⟨⟨Z455,(R Z4514 u100 100),Z455,Z455⟩,⟨Z1345,(R (R Z5278 u38 38) u102 102),Z1345,Z1345⟩,⟨Z2354,Z6143,Z2354,Z2354⟩,⟨Z3451,(R Z6821 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z682,(R Z4774 u100 100),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5622 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6291 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3637,(R (R Z7094 u88 88) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7427 u92 92),(R u65 Z128 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5014 u76 76) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2006,(R (R Z5815 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u116 Z2886 116),Z6536,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4216 u100 100),(R Z7650 u92 92),(R u79 Z335 79)⟩,⟨Z1153,(R (R Z5162 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2155,Z6038,Z2155,Z2155⟩,⟨(R u127 Z3254 127),(R Z6719 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4578 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1411,(R (R Z5434 u38 38) u102 102),Z1411,Z1411⟩,⟨Z2384,(R Z6176 u82 82),Z2384,Z2384⟩,⟨Z3496,Z6852,Z3496,Z3496⟩⟩,⟨⟨Z710,(R Z4849 u100 100),Z710,Z710⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5668 u100 100),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6350 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3668,(R Z7157 u122 122),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R (R Z7211 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z735 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5720 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),(R Z6394 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4006,(R Z7512 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z965,(R Z5051 u76 76),Z965,Z965⟩,⟨Z2049,Z5954,Z2049,Z2049⟩,⟨(R u63 Z3031 63),Z6572,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z380,(R (R Z4335 u38 38) u102 102),(R Z7740 u122 122),Z380⟩,⟨Z1201,Z5235,Z1201,Z1201⟩,⟨(R u108 Z2269 108),Z6079,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3326,(R Z6756 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4648,Z586,Z586⟩,⟨Z1496,(R (R Z5474 u38 38) u102 102),Z1496,Z1496⟩,⟨(R Z2475 u44 44),(R Z6210 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3553,(R Z6953 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7250 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z754 79),(R Z4936 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2792 86),Z6436,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z244,(R Z4064 u76 76),(R (R Z7545 u88 88) u122 122),Z244⟩,⟨(R u116 Z1006 116),Z5094,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2084,(R Z5983 u92 92),Z2084,Z2084⟩,⟨(R u127 Z3166 127),Z6615,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4460,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,(R (R Z5259 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2339,(R Z6115 u88 88),Z2339,Z2339⟩,⟨Z3399,(R Z6797 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),(R Z4736 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z5604,Z1536,Z1536⟩,⟨(R u113 Z2525 113),Z6258,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3604,(R Z7047 u82 82),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7333 u92 92),(R u1 Z91 1)⟩,⟨(R u79 Z792 79),(R (R Z4992 u76 76) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1912,(R (R Z5798 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6478 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4144,Z7612,(R Z295 u102 102)⟩,⟨(R u86 Z1112 86),Z5145,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2133,Z6015,Z2133,Z2133⟩,⟨(R Z3227 u128 128),Z6667,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z466,Z4524,Z466,Z466⟩,⟨Z1362,(R (R Z5282 u38 38) u102 102),Z1362,Z1362⟩,⟨Z2361,Z6148,Z2361,Z2361⟩,⟨Z3456,(R Z6827 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z692,Z4783,Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5629,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6300,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3644,(R Z7111 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7460 u122 122),Z141⟩,⟨Z917,(R (R (R Z5021 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨Z2015,Z5839,Z2015,Z2015⟩,⟨(R (R Z2909 u88 88) u128 128),Z6542,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4220 u38 38) u102 102),(R Z7654 u92 92),(R u79 Z344 79)⟩,⟨Z1168,Z5169,Z1168,Z1168⟩,⟨(R u108 Z2166 108),(R Z6047 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3261 127),Z6738,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4592 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1452,Z5442,Z1452,Z1452⟩,⟨(R Z2395 u102 102),(R Z6184 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3505,Z6870,Z3505,Z3505⟩⟩,⟨⟨Z715,(R (R (R Z4859 u38 38) u100 100) u102 102),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5675 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6361 u88 88),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3684,(R Z7172 u122 122),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R (R Z7227 u82 82) u92 92),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R Z4918 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z5726,Z1770,Z1770⟩,⟨(R u113 Z2744 113),(R (R Z6400 u88 88) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4018,(R Z7522 u88 88),(R u1 Z200 1)⟩,⟨Z970,Z5060,Z970,Z970⟩,⟨(R Z2054 u38 38),Z5960,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨Z392,Z4348,(R Z7765 u122 122),Z392⟩,⟨(R Z1205 u22 22),Z5240,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6088,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3352,(R (R Z6763 u82 82) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R Z590 u44 44),Z4684,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,(R (R Z5478 u38 38) u102 102),Z1503,Z1503⟩,⟨(R Z2479 u44 44),(R Z6219 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3561,(R Z6973 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R (R Z7256 u82 82) u122 122),(R u1 Z42 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,(R Z5770 u100 100),Z1825,Z1825⟩,⟨Z2806,(R Z6448 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z7551 u88 88) u122 122),(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),(R Z5117 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,Z5991,Z2108,Z2108⟩,⟨Z3195,(R Z6628 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z437 65),Z4482,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z5265,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨Z3417,(R Z6802 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z659 79),Z4751,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),(R Z5609 u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2529 113),Z6270,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3616,(R Z7070 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R Z7339 u92 92),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z5803 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2863,(R (R Z6491 u92 92) u122 122),Z2863,Z2863⟩⟩,⟨⟨(R u15 Z308 15),Z4176,(R Z7629 u122 122),(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5153 u100 100),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2141,(R Z6026 u122 122),Z2141,Z2141⟩,⟨(R u63 Z3235 63),(R Z6672 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4554 u38 38) u100 100) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1381,Z5292,Z1381,Z1381⟩,⟨(R Z2370 u38 38),Z6164,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3464,Z6831,Z3464,Z3464⟩⟩,⟨⟨Z696,(R Z4803 u100 100),Z696,Z696⟩,⟨Z1617,Z5647,Z1617,Z1617⟩,⟨(R u49 Z2550 49),Z6316,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3654,(R Z7127 u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z158,Z3885,(R Z7494 u88 88),Z158⟩,⟨Z940,(R (R (R Z5025 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨Z2027,Z5849,Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,Z4236,(R Z7671 u92 92),Z356⟩,⟨(R Z1177 u88 88),Z5177,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2175 108),Z6059,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3268 63),Z6742,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4600 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1469,Z5451,Z1469,Z1469⟩,⟨(R Z2399 u102 102),(R Z6194 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3519,(R Z6889 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z719,(R (R Z4869 u38 38) u102 102),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5689,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2686 116),(R Z6366 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3690,(R Z7181 u82 82),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R (R Z4875 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1727,(R Z5710 u100 100),Z1727,Z1727⟩,⟨(R u49 Z2705 49),(R Z6375 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z164,Z3978,(R (R Z7503 u88 88) u92 92),Z164⟩,⟨Z950,(R Z5035 u76 76),Z950,Z950⟩,⟨Z2036,Z5865,Z2036,Z2036⟩,⟨Z2971,Z6562,Z2971,Z2971⟩⟩,⟨⟨Z369,Z4318,Z7690,Z369⟩,⟨Z1188,Z5191,Z1188,Z1188⟩,⟨(R Z2211 u44 44),Z6067,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3318,(R Z6749 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4610 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z5458,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3536,(R (R Z6905 u82 82) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R (R Z7232 u82 82) u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),(R Z4926 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,Z5737,Z1791,Z1791⟩,⟨(R Z2775 u22 22),Z6416,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z4036,(R Z7529 u88 88),(R u65 Z226 65)⟩,⟨Z976,Z5066,Z976,Z976⟩,⟨(R (R Z2077 u100 100) u102 102),Z5966,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z3152 127),Z6596,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4432 u100 100),Z7799,(R Z402 u88 88)⟩,⟨(R Z1260 u26 26),(R Z5248 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,(R Z6100 u122 122),Z2326,Z2326⟩,⟨Z3376,(R Z6779 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z622 15),Z4710,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),Z5587,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),(R (R Z6231 u82 82) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3585,Z6999,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R (R Z7289 u82 82) u122 122),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R (R Z4981 u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z5787 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6456 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,(R Z4106 u76 76),(R (R Z7563 u88 88) u122 122),Z275⟩,⟨(R u86 Z1057 86),(R (R Z5129 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2119,Z5999,Z2119,Z2119⟩,⟨Z3211,Z6639,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5274 u100 100),Z1341,Z1341⟩,⟨Z2349,Z6136,Z2349,Z2349⟩,⟨Z3436,(R Z6818 u92 92),Z3436,Z3436⟩⟩,⟨⟨Z677,Z4771,Z677,Z677⟩,⟨(R u86 Z1546 86),(R (R Z5618 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2534 113),Z6287,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3632,(R Z7089 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7422 u122 122),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1998,(R (R Z5810 u38 38) u102 102),Z1998,Z1998⟩,⟨Z2883,Z6512,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),Z4204,(R Z7645 u92 92),(R u79 Z328 79)⟩,⟨Z1130,(R (R Z5159 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2146,(R Z6034 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3242 63),(R Z6710 u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4572 u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1399,Z5431,Z1399,Z1399⟩,⟨Z2378,(R Z6171 u82 82),Z2378,Z2378⟩,⟨Z3491,(R Z6847 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z706,Z4838,Z706,Z706⟩,⟨Z1630,Z5659,Z1630,Z1630⟩,⟨(R u49 Z2610 49),Z6344,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3663,(R Z7136 u122 122),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R Z7207 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),(R Z4909 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,(R (R Z5717 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2727 113),(R Z6386 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4000,(R (R Z7508 u88 88) u92 92),(R Z188 u76 76)⟩,⟨Z961,(R Z5044 u76 76),Z961,Z961⟩,⟨Z2040,Z5931,Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R Z6567 u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z377,(R Z4332 u100 100),(R Z7722 u122 122),Z377⟩,⟨Z1192,(R (R Z5213 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u108 Z2219 108),Z6074,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,(R Z6753 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z573,Z4636,Z573,Z573⟩,⟨Z1493,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6206 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3547,(R Z6949 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7241 u82 82),Z35⟩,⟨(R u79 Z751 79),(R Z4930 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6424,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R Z7537 u88 88),(R u65 Z237 65)⟩,⟨Z984,Z5090,Z984,Z984⟩,⟨(R Z2081 u100 100),(R Z5976 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3163 127),Z6603,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4454,(R Z7839 u122 122),Z406⟩,⟨(R u90 Z1267 90),Z5255,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨Z3394,(R (R Z6794 u88 88) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z645 79),Z4726,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),(R Z5598 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z6254,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3595,(R (R Z7039 u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7313 u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),(R Z4988 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R Z5793 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6466 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4124,(R Z7596 u122 122),(R u86 Z285 86)⟩,⟨Z1075,Z5140,Z1075,Z1075⟩,⟨Z2128,Z6007,Z2128,Z2128⟩,⟨(R (R Z3224 u122 122) u128 128),Z6658,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4518 u38 38) u102 102),Z459,Z459⟩,⟨Z1355,(R (R Z5279 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2355,Z6144,Z2355,Z2355⟩,⟨Z3452,(R Z6822 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z684,(R (R Z4775 u38 38) u102 102),Z684,Z684⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5624 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6292 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3639,Z7101,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R (R Z7433 u92 92) u122 122),(R u65 Z129 65)⟩,⟨(R Z887 u22 22),(R (R Z5017 u76 76) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2007,Z5824,Z2007,Z2007⟩,⟨Z2888,Z6538,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4217 u38 38) u102 102),(R (R Z7651 u92 92) u122 122),(R u79 Z340 79)⟩,⟨Z1154,(R (R Z5164 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨(R u127 Z3255 127),Z6721,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z503,(R Z4580 u100 100),Z503,Z503⟩,⟨(R (R Z1418 u26 26) u60 60),Z5435,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2386,(R (R Z6178 u82 82) u88 88),Z2386,Z2386⟩,⟨Z3498,(R Z6855 u122 122),Z3498,Z3498⟩⟩,⟨⟨Z711,(R (R Z4850 u38 38) u102 102),Z711,Z711⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z5671 u100 100),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2632 113),(R Z6352 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3670,Z7159,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R (R Z7213 u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z737 15),(R Z4914 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5721 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R Z6395 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4008,(R Z7518 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z966,(R Z5053 u76 76),Z966,Z966⟩,⟨Z2050,Z5955,Z2050,Z2050⟩,⟨(R u63 Z3035 63),Z6575,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z383,(R (R Z4336 u38 38) u102 102),Z7750,Z383⟩,⟨Z1202,(R Z5237 u100 100),Z1202,Z1202⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6080,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3328,(R Z6757 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u44 44),Z4659,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1497,(R (R Z5475 u38 38) u102 102),Z1497,Z1497⟩,⟨(R Z2476 u44 44),(R Z6211 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3557,(R (R Z6958 u88 88) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7251 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z755 79),(R Z4954 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1817,Z1817⟩,⟨(R u86 Z2794 86),Z6444,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z247,(R Z4072 u76 76),(R Z7546 u88 88),Z247⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5099,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2104,(R Z5984 u92 92),Z2104,Z2104⟩,⟨Z3175,Z6616,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),Z4468,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z5260,Z1287,Z1287⟩,⟨Z2340,Z6120,Z2340,Z2340⟩,⟨Z3412,(R Z6798 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),(R Z4740 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5605,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2526 113),Z6262,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3613,(R Z7049 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R Z7334 u92 92),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,(R (R Z5799 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z6486 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,(R Z4152 u100 100),Z7614,Z300⟩,⟨(R u86 Z1122 86),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2134,Z6016,Z2134,Z2134⟩,⟨(R (R Z3229 u122 122) u128 128),Z6668,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩,⟨⟨Z470,Z4538,Z470,Z470⟩,⟨Z1364,(R (R Z5284 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2364,Z6155,Z2364,Z2364⟩,⟨Z3458,(R (R Z6828 u92 92) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z693,Z4800,Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5634,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6302 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3649,(R Z7112 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z147,Z3880,(R Z7473 u122 122),Z147⟩,⟨Z922,(R (R (R Z5022 u38 38) u76 76) u102 102),Z922,Z922⟩,⟨Z2016,Z5843,Z2016,Z2016⟩,⟨Z2912,Z6543,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4224,(R Z7656 u92 92),(R u79 Z346 79)⟩,⟨Z1171,Z5173,Z1171,Z1171⟩,⟨Z2167,Z6052,Z2167,Z2167⟩,⟨(R (R u127 (R Z3263 u123 123) 127) u128 128),Z6739,(R (R u127 (R Z3263 u123 123) 127) u128 128),(R (R u127 (R Z3263 u123 123) 127) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4594 u38 38) u102 102),Z512,Z512⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R (R Z6185 u82 82) u92 92),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3506,(R Z6873 u122 122),Z3506,Z3506⟩⟩,⟨⟨Z716,(R Z4861 u100 100),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5676 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2680 116),(R Z6362 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3686,(R (R Z7174 u82 82) u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R (R Z7228 u82 82) u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R Z4920 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1773,Z5728,Z1773,Z1773⟩,⟨(R u113 Z2745 113),Z6406,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,(R Z7523 u88 88),(R u1 Z201 1)⟩,⟨Z971,Z5061,Z971,Z971⟩,⟨Z2064,(R Z5961 u82 82),Z2064,Z2064⟩,⟨(R u63 Z3127 63),Z6586,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z394,Z4356,(R Z7768 u122 122),Z394⟩,⟨(R Z1208 u22 22),Z5243,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨Z3357,(R Z6765 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z591 u44 44),Z4692,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,(R (R Z5480 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u108 Z2491 108),(R Z6220 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3572,(R Z6975 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R Z7258 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z761 15),(R Z4962 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1831,(R Z5773 u100 100),Z1831,Z1831⟩,⟨(R u63 Z2811 63),(R Z6450 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z7553 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),(R (R Z5118 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,Z5992,Z2109,Z2109⟩,⟨Z3196,Z6630,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5267,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨Z3418,(R Z6804 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R Z5613 u100 100),Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3617,(R Z7081 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z113,Z3847,(R Z7341 u92 92),Z113⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5002 u76 76) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z5804 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2875,(R (R Z6492 u92 92) u122 122),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z309 15),Z4178,(R Z7632 u122 122),(R u15 Z309 15)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5154 u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2142,(R Z6027 u122 122),Z2142,Z2142⟩,⟨(R u63 Z3237 63),Z6694,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1388 u92 92),Z5294,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2371,(R Z6166 u122 122),Z2371,Z2371⟩,⟨Z3465,Z6835,Z3465,Z3465⟩⟩,⟨⟨Z697,(R (R Z4804 u38 38) u102 102),Z697,Z697⟩,⟨Z1623,Z5651,Z1623,Z1623⟩,⟨(R u49 Z2551 49),Z6328,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3656,Z7128,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R Z7497 u88 88),Z159⟩,⟨Z941,(R (R (R Z5026 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z2028,Z5851,Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z6548,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z359,Z4240,(R (R Z7672 u92 92) u122 122),Z359⟩,⟨(R Z1179 u88 88),Z5183,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2177 108),Z6062,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3272 63),Z6744,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4602 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5454 u100 100),Z1470,Z1470⟩,⟨(R Z2400 u102 102),(R Z6195 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3521,Z6891,Z3521,Z3521⟩⟩,⟨⟨Z720,(R (R Z4870 u38 38) u102 102),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u116 Z2688 116) 124),(R Z6367 u88 88),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3691,(R Z7184 u82 82),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R (R Z7204 u82 82) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z727 15),Z4902,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1733 u38 38),(R Z5713 u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6378 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z165,Z3984,(R (R Z7504 u88 88) u92 92),Z165⟩,⟨Z951,(R Z5038 u76 76),Z951,Z951⟩,⟨Z2037,Z5870,Z2037,Z2037⟩,⟨(R Z2986 u60 60),Z6563,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z372,Z4320,Z7691,Z372⟩,⟨Z1189,Z5210,Z1189,Z1189⟩,⟨(R Z2212 u44 44),Z6068,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R (R Z6750 u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4612 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1483,Z5460,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3539,(R Z6920 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R (R Z7234 u82 82) u92 92),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R (R Z4927 u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z5747,Z1808,Z1808⟩,⟨(R (R Z2776 u22 22) u38 38),Z6420,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z4038,(R (R Z7530 u88 88) u122 122),(R u65 Z227 65)⟩,⟨Z978,Z5069,Z978,Z978⟩,⟨(R (R Z2078 u100 100) u102 102),Z5970,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3153 127),(R Z6598 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4434 u38 38) u102 102),Z7819,(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),(R (R Z5249 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2327,(R Z6102 u82 82),Z2327,Z2327⟩,⟨Z3378,Z6785,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z630 15),Z4712,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1528 86),(R (R Z5589 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2510 49),(R (R Z6232 u82 82) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3589,(R Z7000 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R (R Z7292 u82 82) u122 122),(R u65 Z65 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6458 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4108 u76 76),(R (R Z7566 u88 88) u122 122),(R u86 Z276 86)⟩,⟨(R u86 Z1058 86),Z5135,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,Z6002,Z2121,Z2121⟩,⟨Z3212,Z6647,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),Z4502,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5276 u100 100),Z1343,Z1343⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨Z3437,(R Z6819 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z678,Z4772,Z678,Z678⟩,⟨Z1553,(R (R Z5619 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2535 113),Z6288,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3633,(R Z7091 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7423 u92 92),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2002,(R (R Z5811 u38 38) u102 102),Z2002,Z2002⟩,⟨(R Z2884 u52 52),Z6534,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4208,(R Z7646 u92 92),(R u79 Z331 79)⟩,⟨Z1132,(R (R Z5160 u38 38) u102 102),Z1132,Z1132⟩,⟨Z2153,(R Z6035 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3244 63),(R Z6712 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z492,(R Z4574 u100 100),Z492,Z492⟩,⟨Z1400,Z5432,Z1400,Z1400⟩,⟨Z2380,(R Z6172 u82 82),Z2380,Z2380⟩,⟨Z3493,Z6848,Z3493,Z3493⟩⟩,⟨⟨Z707,(R (R Z4840 u38 38) u102 102),Z707,Z707⟩,⟨Z1631,Z5660,Z1631,Z1631⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6347 u122 122),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3665,(R Z7144 u122 122),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R Z7208 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),(R Z4910 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R (R Z5718 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6387 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4002,(R (R Z7510 u88 88) u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z963,(R Z5047 u76 76),Z963,Z963⟩,⟨Z2047,Z5939,Z2047,Z2047⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z6568 u122 122),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z378,(R (R Z4333 u38 38) u102 102),Z7735,Z378⟩,⟨Z1199,Z5218,Z1199,Z1199⟩,⟨(R u108 Z2224 108),Z6075,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3324,(R Z6754 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z579,Z4638,Z579,Z579⟩,⟨Z1494,(R Z5470 u100 100),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6207 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3550,(R Z6950 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7244 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R Z4933 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5754 u38 38) u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2783 86),Z6426,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4054 u76 76),(R (R Z7538 u88 88) u122 122),(R u65 Z238 65)⟩,⟨Z987,Z5091,Z987,Z987⟩,⟨(R (R Z2082 u100 100) u102 102),Z5978,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4456,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z5257,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2331,Z6108,Z2331,Z2331⟩,⟨Z3395,(R Z6795 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),(R (R Z5599 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2518 49),Z6255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3596,(R (R Z7041 u82 82) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3828,(R Z7316 u88 88),(R Z87 u82 82)⟩,⟨(R u79 Z787 79),(R Z4990 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1897,(R (R Z5796 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z6470 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4132,(R Z7604 u122 122),(R u86 Z287 86)⟩,⟨(R u86 Z1110 86),Z5142,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2130,Z6008,Z2130,Z2130⟩,⟨(R (R Z3225 u122 122) u128 128),Z6659,(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩,⟨⟨Z460,(R (R Z4519 u38 38) u102 102),Z460,Z460⟩,⟨Z1356,(R (R Z5280 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2358,Z6146,Z2358,Z2358⟩,⟨Z3454,(R Z6823 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z688,Z4777,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5626,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6294 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3641,(R Z7106 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,Z7444,(R u65 Z130 65)⟩,⟨(R Z888 u26 26),(R (R Z5018 u76 76) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2009,Z5834,Z2009,Z2009⟩,⟨(R u116 Z2891 116),Z6539,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4218 u38 38) u102 102),(R Z7652 u92 92),(R u79 Z341 79)⟩,⟨Z1155,Z5166,Z1155,Z1155⟩,⟨(R u108 Z2163 108),Z6044,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3256 127),(R Z6731 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4588 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5439,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2390,(R (R Z6179 u82 82) u88 88),Z2390,Z2390⟩,⟨Z3500,(R Z6862 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z712,Z4852,Z712,Z712⟩,⟨Z1659,(R (R Z5673 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R Z7162 u122 122),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z739 15),(R Z4916 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u100 100),(R (R Z5722 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z6398 u88 88) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4012 u100 100),(R Z7520 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z967,(R Z5055 u76 76),Z967,Z967⟩,⟨(R Z2051 u38 38),Z5958,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z3036 63),Z6578,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z386,Z4340,Z7755,Z386⟩,⟨(R Z1203 u22 22),(R (R Z5238 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6086,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3342,(R Z6760 u82 82),Z3342,Z3342⟩⟩,⟨⟨(R Z588 u44 44),Z4664,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,(R (R Z5476 u38 38) u102 102),Z1499,Z1499⟩,⟨(R Z2477 u44 44),(R Z6212 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3559,(R Z6970 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7253 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),(R Z4955 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1819,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1819,Z1819⟩,⟨(R u86 Z2797 86),(R Z6446 u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z249,(R Z4078 u76 76),(R Z7548 u88 88),Z249⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨Z2105,Z5986,Z2105,Z2105⟩,⟨Z3177,Z6623,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4476 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z5261,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2341,(R Z6122 u92 92),Z2341,Z2341⟩,⟨Z3413,(R Z6799 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1538 90),Z5607,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),Z6266,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3614,(R (R Z7052 u82 82) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,(R Z7335 u92 92),(R u1 Z100 1)⟩,⟨(R u79 Z794 79),(R Z4995 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1918 u102 102),(R (R Z5801 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,(R Z6487 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4154 u38 38) u102 102),(R Z7617 u122 122),(R u15 Z302 15)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5149 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2135,Z6022,Z2135,Z2135⟩,⟨(R u63 Z3233 63),(R Z6670 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z472,Z4542,Z472,Z472⟩,⟨Z1366,Z5285,Z1366,Z1366⟩,⟨Z2367,Z6156,Z2367,Z2367⟩,⟨Z3460,Z6829,Z3460,Z3460⟩⟩,⟨⟨Z694,Z4801,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5635,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3651,(R Z7114 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z150,Z3881,(R (R Z7489 u88 88) u92 92),Z150⟩,⟨Z936,(R (R (R Z5023 u38 38) u76 76) u102 102),Z936,Z936⟩,⟨Z2024,Z5846,Z2024,Z2024⟩,⟨(R u49 Z2920 49),Z6544,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4228,(R (R Z7659 u92 92) u122 122),Z353⟩,⟨Z1174,Z5174,Z1174,Z1174⟩,⟨Z2169,(R Z6054 u92 92),Z2169,Z2169⟩,⟨(R u63 Z3266 63),Z6740,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4596 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R (R Z5445 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2397,(R (R Z6186 u82 82) u92 92),Z2397,Z2397⟩,⟨Z3510,(R Z6880 u122 122),Z3510,Z3510⟩⟩,⟨⟨Z717,(R Z4867 u100 100),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5677 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u116 Z2682 116) 124),(R Z6363 u88 88),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3688,(R (R Z7176 u82 82) u92 92),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R (R Z7229 u82 82) u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),(R Z4922 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z5729,Z1785,Z1785⟩,⟨Z2753,Z6408,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z4028,(R Z7524 u88 88),(R u1 Z213 1)⟩,⟨Z972,Z5062,Z972,Z972⟩,⟨Z2065,(R Z5962 u82 82),Z2065,Z2065⟩,⟨(R u63 Z3128 63),Z6587,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z397,Z4360,Z7783,Z397⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨Z2300,Z6096,Z2300,Z2300⟩,⟨Z3372,(R Z6767 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨Z1510,Z5490,Z1510,Z1510⟩,⟨(R u108 Z2493 108),(R Z6226 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3575,(R Z6978 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7274 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),(R Z4963 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5779 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u63 Z2814 63),(R Z6451 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7555 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),Z5120,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2110,Z5994,Z2110,Z2110⟩,⟨Z3197,Z6631,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z441 65),Z4488,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R Z5268 u38 38) u100 100) u102 102),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨Z3420,(R (R Z6805 u88 88) u122 122),Z3420,Z3420⟩⟩,⟨⟨Z669,Z4757,Z669,Z669⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5614 u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2531 113),Z6278,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3618,(R (R Z7083 u88 88) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7382 u122 122),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R (R Z5806 u38 38) u102 102),Z1923,Z1923⟩,⟨(R Z2880 u52 52),Z6494,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z317 15),Z4180,(R Z7641 u92 92),(R u15 Z317 15)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5156 u100 100),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2143,(R Z6028 u122 122),Z2143,Z2143⟩,⟨(R u63 Z3238 63),Z6695,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4560 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5307,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2372 u38 38),(R Z6167 u122 122),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3467,(R Z6838 u122 122),Z3467,Z3467⟩⟩,⟨⟨Z702,Z4812,Z702,Z702⟩,⟨Z1624,(R Z5653 u100 100),Z1624,Z1624⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6334,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3658,Z7131,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z160,Z3914,(R (R Z7500 u88 88) u122 122),Z160⟩,⟨Z943,(R (R (R Z5028 u38 38) u76 76) u102 102),Z943,Z943⟩,⟨Z2029,Z5857,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6554,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z4244,(R Z7674 u92 92),Z364⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2180,Z6063,Z2180,Z2180⟩,⟨(R u63 Z3273 63),Z6746,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4604 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R (R Z5455 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2401,(R Z6196 u82 82),Z2401,Z2401⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩,⟨⟨Z721,(R (R Z4871 u38 38) u102 102),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5706,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 (R u116 Z2691 116) 124),(R Z6370 u88 88),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,⟨Z3694,(R (R Z7188 u82 82) u88 88),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34106 ok34106)
