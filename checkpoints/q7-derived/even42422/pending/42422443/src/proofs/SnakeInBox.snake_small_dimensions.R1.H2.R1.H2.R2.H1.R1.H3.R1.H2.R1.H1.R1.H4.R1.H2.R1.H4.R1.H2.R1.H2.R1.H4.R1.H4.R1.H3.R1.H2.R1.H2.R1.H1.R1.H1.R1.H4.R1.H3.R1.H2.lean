import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s25698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9150422825756193669166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 122609640243282) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130803)) (node (node (lf 92368171745412) (lf 117653516083252) (lf 92368171745412) (lf 92368171745412)) (node (lf 92487031301390908245950482) (lf 12885688384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769369) (lf 9002857866071852417044) (lf 66526963769369) (lf 66526963769369)) (lf 1007727)) (node (node (lf 936836693155233928) (lf 864770299735310352) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023577) (lf 1099000914021089292) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 114362497499206) (lf 15638257863) (lf 15638257863)) (lf 3293461)) (node (node (lf 1269787) (lf 95661001654300) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 14094426194) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040943823) (lf 3260741))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 1080959576402952238) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668770955282) (lf 103363220307976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 66528305946681)) (node (node (lf 13624369291) (lf 12885426211) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 14362312790) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827023) (lf 97867943788586) (lf 1827023) (lf 1827023)) (lf 1958111)) (node (node (lf 14161207443) (lf 864783491727163416) (lf 14161207443) (lf 14161207443)) (node (lf 33539064422427) (lf 1099000914557960212) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196222757368004648) (lf 134154378182736) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522847)) (node (node (lf 33537050976269) (lf 8321925148) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 882810542271004722) (lf 1630279) (lf 1630279)) (lf 141303419314385) (lf 3162451))) (node (node (node (lf 1613957) (lf 136352529055768) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 1116998268757737524) (lf 12550791339) (lf 12550791339)) (node (lf 1777861) (lf 91268860657676) (lf 1777861) (lf 1777861)) (lf 136905641107641)) (node (node (lf 3154255887) (lf 1015843) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 122608834625599) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 118759201898546) (lf 1925349) (lf 1925349)) (lf 17249018049)) (node (node (lf 10000416900) (lf 426008) (lf 10000416900) (lf 10000416900)) (node (lf 1548349) (lf 11409023018) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 7748479288848530505784) (lf 7449976939) (lf 7449976939)) (lf 3457327)) (node (node (lf 1269903) (lf 819747494782468136) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 1099000916973879352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846332147) (lf 3408225))) (node (node (node (lf 13355901063) (lf 11274616867) (lf 13355901063) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038939215151126) (lf 101165002326036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8255332443)) (node (node (lf 1187857) (lf 79168327090192) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 1004418174752014344) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564549) (lf 111063291478076) (lf 7852564549) (lf 7852564549)) (lf 3227913)) (node (node (lf 31337759301641) (lf 1080969471201902616) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 14966734898) (lf 516143) (lf 516143)) (lf 1639378441600868458) (lf 3359035)) (node (node (lf 6509830161) (lf 11275026472) (lf 6509830161) (lf 6509830161)) (node (lf 114362766885004) (lf 1099000917779185732) (lf 114362766885004) (lf 114362766885004)) (lf 112434676557187077582389300) (lf 3244397)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 113261375242286) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 127556167499880) (lf 62127843434513) (lf 62127843434513)) (lf 16577880279)) (node (node (lf 1006739467) (lf 878304194132918326) (lf 1006739467) (lf 1006739467)) (node (lf 133603213631667) (lf 1080969471202164800) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644776150) (lf 101166210285606) (lf 16644776150) (lf 16644776150)) (lf 2105595)) (node (node (lf 1812111379) (lf 131951059927056) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719529) (lf 12819005460) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781959) (lf 13288439878) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 6107144219) (lf 1080959575597105180) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 15570108479) (lf 680003) (lf 680003)) (lf 16040714415) (lf 3211591))) (node (node (node (lf 872488965) (lf 3489947672) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 12214255668) (lf 11342766217) (lf 11342766217)) (node (lf 133605092909203) (lf 115457848393736) (lf 133605092909203) (lf 133605092909203)) (lf 113643749955258445950812216)) (node (node (lf 15944059559947) (lf 14362001443) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864341) (lf 1015898) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450596896) (lf 108863060230186) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2105473)) (node (node (lf 7748434236364146507923) (lf 95661001654296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 1004400584578973734) (lf 103916399648939) (lf 103916399648939)) (node (lf 132506789404841) (lf 134154512400466) (lf 132506789404841) (lf 132506789404841)) (lf 3309863)) (node (node (lf 10478020867438799912972) (lf 102262903357468) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12027736546106338197510) (lf 1004421476105519154) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140753663541456) (lf 3424599))) (node (node (node (lf 2617319431) (lf 13086654492) (lf 2617319431) (lf 2617319431)) (node (lf 15772115115) (lf 737332) (lf 15772115115) (lf 15772115115)) (node (lf 14564237461) (lf 107761535320076) (lf 14564237461) (lf 14564237461)) (lf 136904835801273)) (node (node (lf 5301723143) (lf 113262784905294) (lf 5301723143) (lf 5301723143)) (node (lf 101717107859607) (lf 1004384089891045384) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 103366441533496) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 3691192343) (lf 136347495333912) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 860290894329774122) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255266859) (lf 7969930291925018607676) (lf 8255266859) (lf 8255266859)) (lf 3277107)) (node (node (lf 1564823) (lf 92365016956968) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 1004421476776607804) (lf 129206509461643) (lf 129206509461643)) (lf 16577880243) (lf 3514795))) (node (node (node (lf 22541129293831) (lf 878304193596047406) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971431) (lf 12214829110) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 111060607123476) (lf 135804250415303) (lf 135804250415303)) (lf 16846250171)) (node (node (lf 44531361882121) (lf 79173158928400) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 1004384090159480844) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547845) (lf 127555966140476) (lf 16443547845) (lf 16443547845)) (lf 3178765)) (node (node (lf 31337759285257) (lf 14362001432) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 12616982588) (lf 1564847) (lf 1564847)) (lf 7584211051) (lf 3522875)) (node (node (lf 319523) (lf 11275305000) (lf 319523) (lf 319523)) (node (lf 44535523106831) (lf 1004421477447696454) (lf 44535523106831) (lf 44535523106831)) (lf 13724936103172250566708) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531660455) (lf 11677958190) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16174948559) (lf 81372987424776) (lf 16174948559) (lf 16174948559)) (lf 16577650871)) (node (node (lf 2885804043) (lf 107214598307894) (lf 2885804043) (lf 2885804043)) (node (lf 133053390700723) (lf 13825212494) (lf 133053390700723) (lf 133053390700723)) (node (lf 12765696389844703002650) (lf 114360350015526) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2105535)) (node (node (lf 3422773267) (lf 95660598853656) (lf 3422773267) (lf 3422773267)) (node (lf 105565532897448) (lf 1004406080929234964) (lf 105565532897448) (lf 105565532897448)) (node (lf 1908841) (lf 118760812511306) (lf 1908841) (lf 1908841)) (lf 3473693)) (node (node (lf 12550627475) (lf 102258474123292) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 884799) (lf 1728707) (lf 1728707)) (lf 70926084186217) (lf 3195211))) (node (node (node (lf 4630618117) (lf 107214866432024) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 100063880069172) (lf 12416524425) (lf 12416524425)) (node (lf 16443449555) (lf 134149546344456) (lf 16443449555) (lf 16443449555)) (lf 136905775554745)) (node (node (lf 1206980094371930122) (lf 786499) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 127554758180906) (lf 942181) (lf 942181)) (lf 8658067521)) (node (node (lf 29139004465171) (lf 95663551791128) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 1004411579695415334) (lf 102816351084699) (lf 102816351084699)) (node (lf 136905372803241) (lf 15570141288) (lf 136905372803241) (lf 136905372803241)) (lf 3506473)) (node (node (lf 188431) (lf 13825064988) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 1004406083345154104) (lf 963883583311200390) (lf 963883583311200390)) (lf 7852679251) (lf 3277145))) (node (node (node (lf 4765048839) (lf 113262784528412) (lf 4765048839) (lf 4765048839)) (node (lf 1400973) (lf 1015860) (lf 1400973) (lf 1400973)) (node (lf 2007189) (lf 115458116829196) (lf 2007189) (lf 2007189)) (lf 9187586568371679461560)) (node (node (lf 11745239183) (lf 131954482577520) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 9127583752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 114361557975096) (lf 1990851) (lf 1990851)) (lf 3260675)) (node (node (lf 12282159251) (lf 100062001020952) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 1004417077522071594) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250187) (lf 1099005860212736104) (lf 16846250187) (lf 16846250187)) (lf 3424565)) (node (node (lf 2214830105) (lf 7084369471799921393704) (lf 2214830105) (lf 2214830105)) (node (lf 14027415693) (lf 1004413780731969604) (lf 14027415693) (lf 14027415693)) (lf 9224480056519836713138) (lf 3228003))) (node (node (node (lf 79790579942186610048679940) (lf 100059182432291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 12483035194) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 9932996628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329366077)) (node (node (lf 114908697059469) (lf 8855220860888101011472) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542185) (lf 14966423564) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449944167) (lf 111063828348996) (lf 7449944167) (lf 7449944167)) (lf 3375377)) (node (node (lf 48930482233353) (lf 16643981336) (lf 48930482233353) (lf 48930482233353)) (node (lf 96718788228421268288241696) (lf 14966882372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7449960495) (lf 3440961)) (node (node (lf 1876137) (lf 11677368366) (lf 1876137) (lf 1876137)) (node (lf 131405666967755) (lf 111063493083210) (lf 131405666967755) (lf 131405666967755)) (lf 2023543) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1080959575597514798) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 7969741112153366380552) (lf 1728595) (lf 1728595)) (lf 66528440295481)) (node (node (lf 9597722763) (lf 927848738104918074) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 14362034262) (lf 33538930286643) (lf 33538930286643)) (node (lf 778331) (lf 11140956198) (lf 778331) (lf 778331)) (lf 2056383)) (node (node (lf 10403094675) (lf 6442680344) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261800) (lf 1004417076045676564) (lf 136352328261800) (lf 136352328261800)) (node (lf 66528037642341) (lf 115462680232016) (lf 66528037642341) (lf 66528037642341)) (lf 3408159)) (node (node (lf 33537051025429) (lf 117653515960348) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 16375513151) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13577380161132323242064) (lf 3359055))) (node (node (node (lf 13221568645) (lf 113262784528408) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 102260621656116) (lf 1400875) (lf 1400875)) (node (lf 1728661) (lf 882780301003620360) (lf 1728661) (lf 1728661)) (lf 141303956283609)) (node (node (lf 1155205) (lf 16107724912) (lf 1155205) (lf 1155205)) (node (lf 65424767508503) (lf 1117024657305698416) (lf 65424767508503) (lf 65424767508503)) (node (lf 843811) (lf 101167015591986) (lf 843811) (lf 843811)) (lf 8657969249)) (node (node (lf 10182836931263069331474) (lf 95665833492504) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9224227824150620029098) (lf 1004421475300212774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117020816129425576) (lf 9002839868166017318962) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309867)) (node (node (lf 1319055) (lf 16643981340) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 972882535221231672) (lf 1663051) (lf 1663051)) (lf 8255332435) (lf 3490139))) (node (node (node (lf 13355786375) (lf 136352529055772) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 8322236468) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 134149814779916) (lf 48934106587207) (lf 48934106587207)) (lf 8389615731)) (node (node (lf 11745222791) (lf 864770297587499024) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1004406080123928584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 12348915768) (lf 7852597349) (lf 7852597349)) (lf 3326211)) (node (node (lf 14429905047) (lf 102261024309272) (lf 14429905047) (lf 14429905047)) (node (lf 12886450362) (lf 105014769844266) (lf 12886450362) (lf 12886450362)) (lf 68727060930667) (lf 3506487)) (node (node (lf 2214797329) (lf 105564391079976) (lf 2214797329) (lf 2214797329)) (node (lf 1712325) (lf 1044942878508122180) (lf 1712325) (lf 1712325)) (lf 68727329415221) (lf 3211625))) (node (node (node (lf 9740061028098951421956) (lf 426019) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 63225878454323) (lf 1116994970223067194) (lf 63225878454323) (lf 63225878454323)) (node (lf 1777753) (lf 6936804515414115024916) (lf 1777753) (lf 1777753)) (lf 14020102025498824900668)) (node (node (lf 114909770817673) (lf 9664102416) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524279119913) (lf 1004417075508805644) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986798631) (lf 127556503011396) (lf 7986798631) (lf 7986798631)) (lf 3490065)) (node (node (lf 84628054252200188107210772) (lf 131949717749784) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 141300197728441) (lf 14966931530) (lf 141300197728441) (lf 141300197728441)) (lf 16175194347) (lf 3547567)) (node (node (lf 56628003282983) (lf 9150404811357684154414) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092566125297862) (lf 114362027966544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147447) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 105564793733166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1099000918718709842) (lf 1712209) (lf 1712209)) (lf 16712130791)) (node (node (lf 92368641532038) (lf 13087014964) (lf 92368641532038) (lf 92368641532038)) (node (lf 92487031319405306755432466) (lf 131954281152576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486510616) (lf 972858890620960788) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 974959)) (node (node (lf 936836693155217544) (lf 864770301614358544) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279021593) (lf 1004393986301149204) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638257831) (lf 115462009143366) (lf 15638257831) (lf 15638257831)) (lf 3326229)) (node (node (lf 1946378259) (lf 11677319196) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 14966997074) (lf 565315) (lf 565315)) (lf 16040943791) (lf 3293509))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 1333096278779019272) (lf 1116988373421981742) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16309215443) (lf 107761266884616) (lf 16309215443) (lf 16309215443)) (lf 70926621024345)) (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 786522) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450662480) (lf 101166478721066) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 1958079)) (node (node (lf 12013756563) (lf 11274616856) (lf 12013756563) (lf 12013756563)) (node (lf 67624059232299) (lf 1004396186532397094) (lf 67624059232299) (lf 67624059232299)) (node (lf 13282196226605860044840) (lf 118761349382226) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162407)) (node (node (lf 10477894764999764770828) (lf 12214255644) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687948871) (lf 1004410480989077554) (lf 56630687948871) (lf 56630687948871)) (lf 1153054011731804368) (lf 3277139))) (node (node (node (lf 1105927) (lf 13087244312) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 105561438289972) (lf 11745452171) (lf 11745452171)) (node (lf 2007257) (lf 97865930522636) (lf 2007257) (lf 2007257)) (lf 141303956185305)) (node (node (lf 5301739535) (lf 1015875) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730988573316399126) (lf 122609640030271) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990885) (lf 127555295051826) (lf 1990885) (lf 1990885)) (lf 17248952513)) (node (node (lf 1237015) (lf 117653515960344) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 12819185706) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255283307) (lf 7969840217733447778360) (lf 8255283307) (lf 8255283307)) (lf 3506479)) (node (node (lf 1564827) (lf 837761893560385576) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 1004410481660166204) (lf 15772278987) (lf 15772278987)) (lf 16443662547) (lf 3440993))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 12214599734) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 103364025614356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8255332411)) (node (node (lf 9346855575561) (lf 864770297587531792) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 1004421473286946824) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443580645) (lf 114361826410556) (lf 16443580645) (lf 16443580645)) (lf 3260681)) (node (node (lf 48929945346057) (lf 1116998268757737496) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 12348547128) (lf 1581247) (lf 1581247)) (lf 1639378441399517284) (lf 3391803)) (node (node (lf 6510092321) (lf 11275075624) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 1004413780866187334) (lf 1695823) (lf 1695823)) (lf 13724936103172250681396) (lf 3309933)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 11677728814) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192721) (lf 134153237332076) (lf 62128917192721) (lf 62128917192721)) (lf 16577880247)) (node (node (lf 1812045835) (lf 13087719478) (lf 1812045835) (lf 1812045835)) (node (lf 133602945163411) (lf 1116998268757999680) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033349713947) (lf 103365233573926) (lf 50033349713947) (lf 50033349713947)) (lf 2105591)) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 14966489108) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 134153707094086) (lf 16577781927) (lf 16577781927)) (lf 3522841)) (node (node (lf 3959644179) (lf 1116988373152940060) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 15570821224) (lf 1614019) (lf 1614019)) (lf 8855513644349823500462) (lf 3227975))) (node (node (node (lf 1409359877) (lf 4496719896) (lf 1409359877) (lf 1409359877)) (node (lf 15637749927) (lf 927841584031383604) (lf 15637749927) (lf 15637749927)) (node (lf 1089988771729391762) (lf 118756383326216) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 113643749955258445145505848)) (node (node (lf 15944059559941) (lf 14362894422) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524299797) (lf 16107044960) (lf 64325524299797) (lf 64325524299797)) (node (lf 106390194929471083827036192) (lf 111062083518506) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658067577)) (node (node (lf 1220629) (lf 819750793317302296) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1004403883113906214) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904835915945) (lf 127557845188696) (lf 136904835915945) (lf 136904835915945)) (lf 3326247)) (node (node (lf 270359) (lf 12885426204) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 122607492759602) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1153054011731804368) (lf 3490135))) (node (node (node (lf 4764803079) (lf 107214597963804) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 786484) (lf 15771984011) (lf 15771984011)) (node (lf 16443449493) (lf 108861046964236) (lf 16443449493) (lf 16443449493)) (lf 9445854497302812360920)) (node (node (lf 5301985295) (lf 136352529055834) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 1004393985495842824) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 107764488110136) (lf 1892547) (lf 1892547)) (lf 3195139)) (node (node (lf 5838675991) (lf 8321925144) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 1004406082405629994) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181262891) (lf 1044942872938086468) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 1826967) (lf 92365419610152) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 1044940129527726140) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16846315731) (lf 3539297))) (node (node (node (lf 22541666164743) (lf 13087653934) (lf 22541666164743) (lf 22541666164743)) (node (lf 131403384938639) (lf 1116992771199860790) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 114359142055956) (lf 119311441649815) (lf 119311441649815)) (lf 138004951548090)) (node (node (lf 10035389081661512728588) (lf 756683905725431824) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772715033) (lf 1004393985764278284) (lf 31339772715033) (lf 31339772715033)) (node (lf 2007269) (lf 12617351228) (lf 2007269) (lf 2007269)) (lf 3244301)) (node (node (lf 48929945329673) (lf 737304) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 12819333180) (lf 1581121) (lf 1581121)) (lf 7584211047) (lf 3350935)) (node (node (lf 352291) (lf 92367299018792) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 108864469827654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114419) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 9150512897748741242926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027448465) (lf 6789068426640514777096) (lf 14027448465) (lf 14027448465)) (lf 2039929)) (node (node (lf 5033287691) (lf 1116999922186387510) (lf 5033287691) (lf 5033287691)) (node (lf 133053122240658) (lf 131955220676686) (lf 133053122240658) (lf 133053122240658)) (node (lf 12765696389844702937114) (lf 115459861659686) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2056439)) (node (node (lf 5570256915) (lf 3489890328) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 1004410478975811604) (lf 136352328261814) (lf 136352328261814)) (node (lf 66528037642343) (lf 127556905664586) (lf 66528037642343) (lf 66528037642343)) (lf 3490077)) (node (node (lf 12550627467) (lf 105557411659804) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1564780) (lf 1613893) (lf 1613893)) (lf 62129722695761) (lf 3244363))) (node (node (node (lf 4630683653) (lf 286744) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 12482723892) (lf 15637881001) (lf 15637881001)) (node (lf 14564352149) (lf 6936804508817045258248) (lf 14564352149) (lf 14564352149)) (lf 136905775456473)) (node (node (lf 1206980094170578948) (lf 1597536) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 16107143280) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 11409391658) (lf 876647) (lf 876647)) (lf 8658034801)) (node (node (lf 15944596496389) (lf 95663954444312) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109995) (lf 1004413778718703654) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117024664621465828) (lf 134155988795496) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 14362001436) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 1004410481391730744) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7852679219) (lf 3359067))) (node (node (node (lf 9597689991) (lf 117660831105052) (lf 9597689991) (lf 9597689991)) (node (lf 12684976269) (lf 113258019799092) (lf 12684976269) (lf 12684976269)) (node (lf 16443285653) (lf 118756651761676) (lf 16443285653) (lf 16443285653)) (lf 9445854497302006923448)) (node (node (lf 13892722831) (lf 79166716444688) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 14966390792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089999768121016514) (lf 115461069619256) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3285391)) (node (node (lf 14429642899) (lf 1116992771199516696) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 945860936517435434) (lf 68723839311901) (lf 68723839311901)) (lf 16846250155) (lf 3506485)) (node (node (lf 2214830097) (lf 100066832859176) (lf 2214830097) (lf 2214830097)) (node (lf 1663173) (lf 1004417079266902084) (lf 1663173) (lf 1663173)) (lf 2007157) (lf 3309923))) (node (node (node (lf 9739988966106397196292) (lf 100060054863924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 131953878499386) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 134150351650836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020102025499227619436)) (node (node (lf 114908697059465) (lf 9150368766067990708240) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953542169) (lf 860288693293219852) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986815079) (lf 114362363281476) (lf 7986815079) (lf 7986815079)) (lf 3408145)) (node (node (lf 48932092846089) (lf 1015832) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 13289119814) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7449927727) (lf 3473729)) (node (node (lf 1876101) (lf 95663954493486) (lf 1876101) (lf 1876101)) (node (lf 131405666967751) (lf 1099000918181838922) (lf 131405666967751) (lf 131405666967751)) (lf 8121147507) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 1116988373153349678) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 93467615510536) (lf 50033618214931) (lf 50033618214931)) (lf 70926621122665)) (node (node (lf 10403029131) (lf 107214866694202) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 14362083414) (lf 31339638579221) (lf 31339638579221)) (node (lf 778327) (lf 134151559610406) (lf 778327) (lf 778327)) (lf 2023663)) (node (node (lf 12013707411) (lf 131948911755288) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 66528037642281) (lf 118761215164496) (lf 66528037642281) (lf 66528037642281)) (lf 3440927)) (node (node (lf 33537051025421) (lf 6040223772) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459221259480481796) (lf 16376127604) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13577380161132323209296) (lf 3457359))) (node (node (node (lf 10000375941) (lf 117660831105048) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 102261024309300) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443400389) (lf 8560262102494514708488) (lf 16443400389) (lf 16443400389)) (lf 141303956283577)) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 122604673818632) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 103366038880306) (lf 942187) (lf 942187)) (lf 8657969217)) (node (node (lf 10182836929063844724740) (lf 100059182432280) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 1044957720237375526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117024664621465768) (lf 9002857882564526833714) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326251)) (node (node (lf 1564833) (lf 1015836) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 1004421476508172344) (lf 58829979639883) (lf 58829979639883)) (lf 8255332403) (lf 3539291))) (node (node (node (lf 11208351879) (lf 13087244316) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 105565330604086) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587159) (lf 91269397528596) (lf 48934106587159) (lf 48934106587159)) (lf 8389615723)) (node (node (lf 13892706439) (lf 9663873040) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 1004410478170505224) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 134152767569976) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 102262903357464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 1099000916034355242) (lf 532543) (lf 532543)) (lf 68727060930661) (lf 3522871)) (node (node (lf 4362346521) (lf 9150449844055423057960) (lf 4362346521) (lf 4362346521)) (node (lf 14027366541) (lf 107764958199876) (lf 14027366541) (lf 14027366541)) (lf 68727597867109) (lf 3309929))) (node (node (node (lf 92918464454791) (lf 548916) (lf 92918464454791) (lf 92918464454791)) (node (lf 32439284424723) (lf 113262583201856) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769431) (lf 7231952420594004721684) (lf 66526963769431) (lf 66526963769431)) (lf 1056891)) (node (node (lf 720655664502898824) (lf 79173159125008) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279119897) (lf 1004421473555382284) (lf 66524279119897) (lf 66524279119897)) (node (lf 6912794663) (lf 13154222148) (lf 6912794663) (lf 6912794663)) (lf 3178773)) (node (node (lf 84628054252196339615170568) (lf 92362466721820) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 869299194305118368) (lf 13959299135) (lf 869299194305118368) (lf 869299194305118368)) (lf 16175194343) (lf 3178821)) (node (node (lf 56628540203047) (lf 819750798014988334) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191291231262545068174) (lf 122609506025552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7986896951) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 864786792409727022) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 122610042896472) (lf 62128917192783) (lf 62128917192783)) (lf 16712130775)) (node (node (lf 92368641532036) (lf 8322048052) (lf 92368641532036) (lf 92368641532036)) (node (lf 92487031319406406267060242) (lf 136352327729216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1549304248956297240) (lf 93469628776486) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 909375)) (node (node (lf 1204243) (lf 113259361976336) (lf 1204243) (lf 1204243)) (node (lf 94300641436780481776877592) (lf 1004396185324437524) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16040911047) (lf 118760544075846) (lf 16040911047) (lf 16040911047)) (lf 3408153)) (node (node (lf 1946378251) (lf 963865983540641820) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 14497079384) (lf 581699) (lf 581699)) (lf 16040911055) (lf 3342661))) (node (node (node (lf 873778601320824964) (lf 13087408144) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1333122668064743462) (lf 837769590141796404) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14430134419) (lf 111059801817096) (lf 14430134419) (lf 14430134419)) (lf 66527500640313)) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 16107044954) (lf 33538930286613) (lf 33538930286613)) (node (lf 12986944728738332016672) (lf 103365502009386) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 1827007)) (node (node (lf 14161240211) (lf 963862685005709336) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 12819152934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860028456) (lf 127557442535506) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227943)) (node (node (lf 10478020867438799962132) (lf 864793387331960860) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 47834057990151) (lf 1004411580500721714) (lf 47834057990151) (lf 47834057990151)) (lf 140753663541480) (lf 3293523))) (node (node (node (lf 1006706695) (lf 3489947676) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 13825065012) (lf 15772016811) (lf 15772016811)) (node (lf 1777813) (lf 101164465455116) (lf 1777813) (lf 1777813)) (lf 141303956185273)) (node (node (lf 3154239499) (lf 1597564) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957927) (lf 122610042732607) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 11946262578) (lf 1876163) (lf 1876163)) (lf 141303889133760)) (node (node (lf 1677910035) (lf 6442876952) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 14966669354) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 846777892263657528) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 1826971) (lf 864783491727261736) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 1004411581171810364) (lf 13893197963) (lf 13893197963)) (lf 16443662515) (lf 3473761))) (node (node (node (lf 1122313) (lf 95661001654307) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 131953610063926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 107762072190996) (lf 119311441748167) (lf 119311441748167)) (lf 8255135803)) (node (node (lf 44531361898509) (lf 9663905808) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558569) (lf 105012488142856) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241477) (lf 115461338054716) (lf 15638241477) (lf 15638241477)) (lf 3293449)) (node (node (lf 48932092846103) (lf 105561438289944) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564859) (lf 12819300408) (lf 1564859) (lf 1564859)) (lf 1639378441600868452) (lf 3440955)) (node (node (lf 12953329809) (lf 131952670539816) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 1004417079401119814) (lf 44535523139655) (lf 44535523139655)) (lf 13724918087124272316468) (lf 3342701)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 127005875314855) (lf 131953073193006) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513271052884099088) (lf 134155384815724) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16577781975)) (node (node (lf 2885787659) (lf 927848737836482614) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 1080969472007602240) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694811) (lf 107763280150566) (lf 67626072694811) (lf 67626072694811)) (lf 2105583)) (node (node (lf 5570207763) (lf 9664692240) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297257) (lf 1004400583371014164) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 114362765934666) (lf 15503777959) (lf 15503777959)) (lf 3375389)) (node (node (lf 6107127819) (lf 95665833492508) (lf 6107127819) (lf 6107127819)) (node (lf 1630403) (lf 15570108511) (lf 1630403) (lf 1630403)) (lf 1974385) (lf 3260743))) (node (node (node (lf 4630585349) (lf 13086654488) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 100062001020980) (lf 101716168335497) (lf 101716168335497)) (node (lf 1777875) (lf 127552476479496) (lf 1777875) (lf 1777875)) (lf 136905775554793)) (node (node (lf 9887580933094851559428) (lf 1597530) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716799950966136882) (lf 16643981408) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 843877) (lf 114360618450986) (lf 843877) (lf 843877)) (lf 8658067569)) (node (node (lf 15944596496403) (lf 837765192095219736) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393267) (lf 1004406082137194534) (lf 138001394393267) (lf 138001394393267)) (node (lf 136905372803301) (lf 14496399448) (lf 136905372803301) (lf 136905372803301)) (lf 3375401)) (node (node (lf 221207) (lf 105559559241756) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 1099000916571226162) (lf 118211393151111) (lf 118211393151111)) (lf 140753663492304) (lf 3539287))) (node (node (node (lf 2617368583) (lf 107214866432028) (lf 2617368583) (lf 2617368583)) (node (lf 1053944579064422538) (lf 16107044916) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 2007237) (lf 111060070252556) (lf 2007237) (lf 2007237)) (lf 9445854497302812360888)) (node (node (lf 9731956875) (lf 136352529055840) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 9127321608) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 108863999754296) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 3691175955) (lf 864791188308672536) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860061) (lf 882810541734133802) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 9003056050843736145988) (lf 16040943819) (lf 16040943819)) (lf 3326259)) (node (node (lf 1826959) (lf 1080956277062271016) (lf 1826959) (lf 1826959)) (node (lf 14027415749) (lf 1099000917242314812) (lf 14027415749) (lf 14027415749)) (lf 16846315699) (lf 3162467))) (node (node (node (lf 13745036271621) (lf 1080959575597105187) (lf 13745036271621) (lf 13745036271621)) (node (lf 855780147877691534) (lf 105565599039546) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (lf 68727732084845)) (node (node (lf 10035389081661512728584) (lf 92368640737296) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279136297) (lf 860280996711710732) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876165) (lf 134153036005436) (lf 1876165) (lf 1876165)) (lf 3293453)) (node (node (lf 48932092846101) (lf 786456) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 14966816828) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7584211023) (lf 3375425)) (node (node (lf 417827) (lf 819750793317351470) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 122608834936902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712114405) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 95663954804782) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16174948497) (lf 666607518889443336) (lf 16174948497) (lf 16174948497)) (lf 66528440393833)) (node (node (lf 2885902347) (lf 107214598537270) (lf 2885902347) (lf 2885902347)) (node (lf 133053390676114) (lf 136353267253326) (lf 133053390676114) (lf 133053390676114)) (node (lf 1826911) (lf 118758396592166) (lf 1826911) (lf 1826911)) (lf 2056431)) (node (node (lf 5570453523) (lf 105557411463192) (lf 5570453523) (lf 5570453523)) (node (lf 136351858475176) (lf 1004411578487455764) (lf 136351858475176) (lf 136351858475176)) (node (lf 62129454243881) (lf 13556875338) (lf 62129454243881) (lf 62129454243881)) (lf 3522845)) (node (node (lf 102264984453258) (lf 426012) (lf 102264984453258) (lf 102264984453258)) (node (lf 178127595151426) (lf 884831) (lf 178127595151426) (lf 178127595151426)) (lf 70926084186193) (lf 3293515))) (node (node (node (lf 10000343173) (lf 548888) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 927843783054671924) (lf 15637749897) (lf 15637749897)) (node (lf 1728709) (lf 7231952413996934955016) (lf 1728709) (lf 1728709)) (lf 136905775456441)) (node (node (lf 1206980094371930116) (lf 16107044899) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339772698647) (lf 16644014200) (lf 31339772698647) (lf 31339772698647)) (node (lf 942183) (lf 134151828045866) (lf 942183) (lf 942183)) (lf 8658034785)) (node (node (lf 29139004497941) (lf 1080959575597105176) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260044443) (lf 1004417077253636134) (lf 138001260044443) (lf 138001260044443)) (node (lf 9150666052579048063144) (lf 16375513196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244331)) (node (node (lf 1319067) (lf 786460) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 1004411580903374904) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986896979) (lf 3391835))) (node (node (node (lf 10134560903) (lf 13087014940) (lf 10134560903) (lf 10134560903)) (node (lf 1548429) (lf 117654187327540) (lf 1548429) (lf 1548429)) (node (lf 1098997070428668052) (lf 127552744914956) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 9445854496202495295672)) (node (node (lf 11745222795) (lf 79168327057424) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1004403881100640264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 118759604551736) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 12282159239) (lf 864793387331960856) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 1004418177033715754) (lf 68723570810909) (lf 68723570810909)) (lf 15772246187) (lf 3359031)) (node (node (lf 4362346525) (lf 9150404808059149271080) (lf 4362346525) (lf 4362346525)) (node (lf 13624713357) (lf 1004418178778546244) (lf 13624713357) (lf 13624713357)) (lf 68727597867123) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 107214597963828) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 6789203541226405904404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020102025499227619388)) (node (node (lf 114908697043081) (lf 819734300642934800) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023605) (lf 1004410478438940684) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047274567) (lf 115461874925636) (lf 7047274567) (lf 7047274567)) (lf 3440913)) (node (node (lf 84626873552489231146975240) (lf 136347495694360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 14966898758) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7449731119) (lf 3506497)) (node (node (lf 15302197380) (lf 95665833541678) (lf 15302197380) (lf 15302197380)) (node (lf 114912858267791) (lf 1004418179583852624) (lf 114912858267791) (lf 114912858267791)) (lf 8121147495) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 95665833902126) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470404365078690807826) (lf 97865662087176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 66528306077785)) (node (node (lf 11476770955) (lf 1116999922454822970) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 131955757547606) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 6936804525309719674918) (lf 778319) (lf 778319)) (lf 2023647)) (node (node (lf 14161191059) (lf 92362466721816) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 1004421474092253204) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196226605860044900) (lf 127557308317776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473695)) (node (node (lf 18143888187405) (lf 6442876956) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 16376389748) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13577380161132188991568) (lf 3490127))) (node (node (node (lf 1155205) (lf 13086965784) (lf 1155205) (lf 1155205)) (node (lf 10994736874783047434250) (lf 102262903357492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14161584277) (lf 972852293551194120) (lf 14161584277) (lf 14161584277)) (lf 136905641238745)) (node (node (lf 1140973579) (lf 16643981379) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407855654) (lf 122606687084582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 107764085456946) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657838145)) (node (node (lf 10182836931262867980292) (lf 102258474123288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 122606687453222) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117024664621449384) (lf 945853785531105330) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359023)) (node (node (lf 1826977) (lf 783718697629237288) (lf 1826977) (lf 1826977)) (node (lf 50033081278475) (lf 1044940129259290680) (lf 50033081278475) (lf 50033081278475)) (lf 7718199347) (lf 3318163))) (node (node (node (lf 13355835527) (lf 92362466721827) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 9150449851752004452406) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 93468420816916) (lf 48934106488855) (lf 48934106488855)) (lf 8389615707)) (node (node (lf 13892968591) (lf 1116971880478343184) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 1004411577682149384) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 107764756545596) (lf 7852630117) (lf 7852630117)) (lf 3178761)) (node (node (lf 13745439023113) (lf 12885426200) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 11945893938) (lf 516155) (lf 516155)) (lf 13429788193594314408036) (lf 3178809)) (node (node (lf 6509830169) (lf 113260972589096) (lf 6509830169) (lf 6509830169)) (node (lf 1712269) (lf 122608700719172) (lf 1712269) (lf 1712269)) (lf 68727597867061) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 1597492) (lf 92918464454789) (lf 92918464454789)) (node (lf 63225878470707) (lf 117660629778496) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287348761) (lf 828743702544842772) (lf 53332287348761) (lf 53332287348761)) (lf 1056879)) (node (node (lf 936828446616682632) (lf 9150404794865009737744) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953443865) (lf 1044940126306500620) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040927463) (lf 134153572876356) (lf 16040927463) (lf 16040927463)) (lf 3195157)) (node (node (lf 84628054252200188107210760) (lf 11274616860) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1153027620231151800) (lf 13960208464) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16175194319) (lf 3195205)) (node (node (lf 56628540137479) (lf 102266258800686) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125297806) (lf 1099000918584492112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798647) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 864786794288775214) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 1099000919121363032) (lf 53331750412305) (lf 53331750412305)) (lf 16712130743)) (node (node (lf 1138699) (lf 13087244340) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 12885917760) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885015) (lf 97867675353126) (lf 16711885015) (lf 16711885015)) (lf 115457138689183988937637950)) (node (node (lf 1543675923) (lf 9664462864) (lf 1543675923) (lf 1543675923)) (node (lf 94300641405253634983526424) (lf 9932627988) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16040911015) (lf 127556637229126) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 3959660571) (lf 95663954444316) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 14967046232) (lf 614467) (lf 614467)) (lf 16040911023) (lf 3162439))) (node (node (node (lf 1089541) (lf 13086457880) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 864791188308672564) (lf 12416524455) (lf 12416524455)) (node (lf 16309182611) (lf 114358336749576) (lf 16309182611) (lf 16309182611)) (lf 113643749955258445950943288)) (node (node (lf 1155085) (lf 13826023502) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 16643981402) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450662432) (lf 107763548586026) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 9445859000902036996286)) (node (node (lf 14161436819) (lf 1116985074618007576) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 14966636582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136905372803303) (lf 14093746258) (lf 136905372803303) (lf 136905372803303)) (lf 3260711)) (node (node (lf 10478020867438799962124) (lf 12482723868) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12027736550504854511682) (lf 1004418177570586674) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507124957392) (lf 3342675))) (node (node (node (lf 1543577607) (lf 4496719900) (lf 1543577607) (lf 1543577607)) (node (lf 12550758539) (lf 14362001460) (lf 12550758539) (lf 12550758539)) (node (lf 16443449541) (lf 103363488743436) (lf 16443449541) (lf 16443449541)) (lf 141303956054201)) (node (node (lf 5301723147) (lf 1080977167783411747) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 860264503768612872) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 134152364916786) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 1677910023) (lf 131948911951896) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311931) (lf 1004403883382341674) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 9002857885863061717048) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 1237135) (lf 11274715176) (lf 1237135) (lf 1237135)) (node (lf 15772246155) (lf 1004417078730031164) (lf 15772246155) (lf 15772246155)) (lf 16577880275) (lf 3490145))) (node (node (node (lf 13745036271623) (lf 95662008336430) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218744414351) (lf 136351656640566) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 108861583835156) (lf 135804250415315) (lf 135804250415315)) (lf 16846315707)) (node (node (lf 18143082815497) (lf 79171279880208) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558553) (lf 1099000913752653832) (lf 35737953558553) (lf 35737953558553)) (node (lf 1908965) (lf 118759872987196) (lf 1908965) (lf 1908965)) (lf 3326217)) (node (node (lf 18143619751945) (lf 13825064984) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 14966784056) (lf 1564855) (lf 1564855)) (lf 1957999) (lf 3506491)) (node (node (lf 12886220944) (lf 136350717116456) (lf 12886220944) (lf 12886220944)) (node (lf 61028331806791) (lf 1004418178912763974) (lf 61028331806791) (lf 61028331806791)) (lf 13724936101522781798452) (lf 3211631)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 819750800968704134) (lf 136351119769646) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1513271053890756624) (lf 76974940848136) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16577781943)) (node (node (lf 5033271307) (lf 963877534855512118) (lf 5033271307) (lf 5033271307)) (node (lf 102266796662930) (lf 117661569302606) (lf 102266796662930) (lf 102266796662930)) (node (lf 12765570287405265141786) (lf 108862791794726) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2105567)) (node (node (lf 5570224147) (lf 92361661317144) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184553) (lf 1004403881905946644) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076870068535266164902) (lf 115462277578826) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773)) (node (node (lf 6107389979) (lf 100059182432284) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 15571083368) (lf 1663171) (lf 1663171)) (lf 62129856946281) (lf 3162443))) (node (node (node (lf 1409392645) (lf 107214597963800) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 1116992771199516724) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564352197) (lf 9127690248) (lf 14564352197) (lf 14564352197)) (lf 136905775554777)) (node (node (lf 1206973497100812292) (lf 786467) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11363716799950966136852) (lf 1015904) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 876645) (lf 118758665027626) (lf 876645) (lf 876645)) (lf 8658067553)) (node (node (lf 29138736029715) (lf 11677319192) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001394393259) (lf 1004410480183771174) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835899561) (lf 134154915053656) (lf 136904835899561) (lf 136904835899561)) (lf 3424553)) (node (node (lf 221199) (lf 105561438289948) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 860290895269298232) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1990771) (lf 3211609))) (node (node (node (lf 4764917767) (lf 1597468) (lf 4764917767) (lf 4764917767)) (node (lf 1548459) (lf 16643981364) (lf 1548459) (lf 1548459)) (node (lf 1613973) (lf 114358605185036) (lf 1613973) (lf 1613973)) (lf 9445854497302812229816)) (node (node (lf 9731956871) (lf 13087244384) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 12818907144) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 111063023042616) (lf 1925315) (lf 1925315)) (lf 3227907)) (node (node (lf 5838921751) (lf 12214255640) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977629) (lf 1004410480452206634) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943787) (lf 1098986069003436100) (lf 16040943787) (lf 16040943787)) (lf 3375413)) (node (node (lf 8191210140627507527822) (lf 92367298658344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712331) (lf 1004411581708681284) (lf 1712331) (lf 1712331)) (lf 16309182643) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 1080959575597277230) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260774) (lf 12482986042) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 127553281785876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 70926889558125)) (node (node (lf 10035389081661512712200) (lf 95667175669776) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136281) (lf 12818939916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 108864805060676) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 31338296188937) (lf 16107044888) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705601592) (lf 13154902084) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7584210991) (lf 3408193)) (node (node (lf 1384581) (lf 837765192095268910) (lf 1384581) (lf 1384581)) (node (lf 114912858300615) (lf 1099000917913403462) (lf 114912858300615) (lf 114912858300615)) (lf 136355885498596) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 1116988373153300526) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773392) (lf 91268592222216) (lf 131955422773392) (lf 131955422773392)) (lf 66528440295513)) (node (node (lf 5033517067) (lf 13087752250) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376620322962) (lf 13825441870) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 794719) (lf 127554489745446) (lf 794719) (lf 794719)) (lf 2056415)) (node (node (lf 10134659219) (lf 229400) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780456) (lf 1004413777510744084) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66527500754985) (lf 134153975529546) (lf 66527500754985) (lf 66527500754985)) (lf 3359007)) (node (node (lf 15944730714125) (lf 113254932578332) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125514752004) (lf 1826924) (lf 178125514752004) (lf 178125514752004)) (lf 13577312605488510992464) (lf 3342667))) (node (node (node (lf 1122437) (lf 1597464) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 963872580610506804) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 2007251) (lf 828737105475076104) (lf 2007251) (lf 2007251)) (lf 141303956283625)) (node (node (lf 1187981) (lf 16107044931) (lf 1187981) (lf 1187981)) (node (lf 65424767508519) (lf 131949717749856) (lf 65424767508519) (lf 65424767508519)) (node (lf 843843) (lf 7453331375972059414570) (lf 843843) (lf 843843)) (lf 8658034753)) (node (node (lf 10182728842672787832836) (lf 1116988373152940056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 1004418176765280294) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1080992019110461608) (lf 6936804531906789441586) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260715)) (node (node (lf 1319063) (lf 16107044892) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1004418177973239864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986896947) (lf 3440987))) (node (node (node (lf 11208302727) (lf 131954482479132) (lf 11208302727) (lf 11208302727)) (node (lf 12617859212) (lf 117656066375732) (lf 12617859212) (lf 12617859212)) (node (lf 1761367) (lf 9396125708) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 13892706443) (lf 819734300642705424) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 860290892048072712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 127555697705016) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 14429642887) (lf 12482723864) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 1004421475568648234) (lf 12953559227) (lf 12953559227)) (lf 1126030764498567338) (lf 3424567)) (node (node (lf 6509830173) (lf 102265856147496) (lf 6509830173) (lf 6509830173)) (node (lf 1663117) (lf 1004421477313478724) (lf 1663117) (lf 1663117)) (lf 66528306159669) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 107214866432052) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439284441139) (lf 12483264570) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 6936777493816350752788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227553852)) (node (node (lf 114909770817677) (lf 864770297587728400) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638497305) (lf 1004411577950584844) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047274535) (lf 118760409858116) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 84628054144109948558278664) (lf 8322285592) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115557171361) (lf 13557555274) (lf 106115557171361) (lf 106115557171361)) (lf 110620845065368920025317422) (lf 3522881)) (node (node (lf 1368103) (lf 819750796135940142) (lf 1368103) (lf 1368103)) (node (lf 131405666967695) (lf 1004421478118785104) (lf 131405666967695) (lf 131405666967695)) (lf 8121147479) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 9150666020136072118318) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512451469747699730) (lf 101164197019656) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 66528306077753)) (node (node (lf 11476885643) (lf 107214866972730) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 136353804124246) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827031) (lf 8560262118987189125158) (lf 1827031) (lf 1827031)) (lf 2023615)) (node (node (lf 12013723795) (lf 819747494782369816) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232307) (lf 122605479493652) (lf 67624059232307) (lf 67624059232307)) (node (lf 13282160193960349040680) (lf 13959528528) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490079)) (node (node (lf 33537319477261) (lf 131948911951900) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613957) (lf 1004406082942500914) (lf 1613957) (lf 1613957)) (lf 132507192074449) (lf 3244369))) (node (node (node (lf 1220741) (lf 13087014936) (lf 1220741) (lf 1220741)) (node (lf 10994736881380117200906) (lf 12885426228) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443400341) (lf 81373255860236) (lf 16443400341) (lf 16443400341)) (lf 136905641238713)) (node (node (lf 1140973575) (lf 16644595832) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 1826879) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 114361155321906) (lf 1892581) (lf 1892581)) (lf 17249018097)) (node (node (lf 10182836931263069331460) (lf 105557411659800) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227823600260169882) (lf 1099000915765919782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 7305757431078695960632) (lf 1925227) (lf 1925227)) (lf 3440943)) (node (node (lf 1269911) (lf 95668786282536) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 122607895412792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577896691) (lf 3375457))) (node (node (node (lf 11208417415) (lf 92363473453096) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 113261912113206) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 97866467393556) (lf 47834326425623) (lf 47834326425623)) (lf 8389615675)) (node (node (lf 7600842263877932630150) (lf 783705503086903312) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 1004413776705437704) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315693637) (lf 108864268189756) (lf 7315693637) (lf 7315693637)) (lf 3211529)) (node (node (lf 48929945346069) (lf 105559559241752) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 12819251250) (lf 516151) (lf 516151)) (lf 1639371844329750628) (lf 3326265)) (node (node (lf 4362346513) (lf 117659019165736) (lf 4362346513) (lf 4362346513)) (node (lf 1613965) (lf 1098986074036666436) (lf 1613965) (lf 1613965)) (lf 13724936103172250681444) (lf 3195245))) (node (node (node (lf 79174032212100) (lf 113262784528436) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878437907) (lf 12885639232) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526426882073) (lf 9002839851673342902292) (lf 66526426882073) (lf 66526426882073)) (lf 1007735)) (node (node (lf 936836693155233932) (lf 105562780467216) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524816023593) (lf 105012756578316) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577798375) (lf 111063962566726) (lf 16577798375) (lf 16577798375)) (lf 3277077)) (node (node (lf 84628054252200188107194376) (lf 92365419511836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1153027620231151776) (lf 14966980688) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16175194287) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 837765194645454894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 1004421478253002834) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986667575) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p25698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4421543b5871a0ed223bc49f08ed11d624f847488e7127c23942d186ce0b4216ac36705a90ede1c683b687670e341d943af871a0eba1d8c38d076111be24f846e88e3127c238437d86c60df21bdc36306f5390e1c68e429ccb13ac6f94d9b893e366a6d2c3671b49398e27185ee9cc3125c25387c110221c3c1ae81871b32069c05d80a701f5397e3fb85e49cbb05e472dc7c30e0f200c38347198e3206ca72cc0331b61395e09e8e558e0636c2729c4c90bdd1cbe401872e8f571f243d5475790061d5a728c57f0b49393e0378c1e9c9b083c1088013097e07d2725c5e51b6239263c187fa9c8f042c1cd4e458e021fea135c6a704d6073a721c0630a1a0eda06ac0d901aa0092720c4970d7a129a719ce411c66248c17389d29c670bf47194e4192ba296c17589d89c7f061c0d24e3d83ae1f2c0d287158ef21c5252ec1e314b912ae24b84aa93a3140c29c494d8af615e426949218f8620064018800923f25344e8892105d2247a4e8c30105de27424a6c30305da0bfc4a649db8a0614d21cdc383006604ec381839a85cb276c172438b87220e2c22a4e3b92e201bc4854a5d892e1af42538dd306e50cee1b2833a8e77151c04684bd047a1f543b5873a93b7276c17e82e713a9276e4ed82eb14b90b964a9892705ca258a71cc057042938de28585070d4d0a060f682809c6b151c0f58db69c67253c172895c9c6313d4025852100ee38be3ed86e58f7a1b92716c38d0a020eca6c2c50304211cf66c2873c9c57030413242bb89f216dc15d84bd04021b6c3ea433d86ca0cf2714c6ab0bba19d2139c36904e5385670a8e1c9c4f07a402482029c4b136c2904e2384de38862c3858309a5387e22c84829c3b07ac046823e9c3711fc23e8aac9c33136c1cd4e17844e0b5410b4e158f221ba2520cc1f01d23112517cc61183e05ac66a49499aba25245208a27060228ba520c2e705de29024a4cd5d129224ec174893e9c2700fc0a04e118d261a243294e0f8d5a19d2706cc8d043e33e26bbc3870a9635dc6b2439980620e626b2c1eb012e08fa1cec4df0a8e0e0c0f5808d006208fc399839c8f071ef43c147d189da01040fa473589d617ba380c7bd0e011c9618185e48e071e1437bc76b0e05195e26384c90cd517ee26084c30cd506062868d64829b102c0f086b9092e15bc1b080c106361efc3e288190fe21c5c39e88170dee1fbc705826501d603b42cc859b047213dc024808d0052151c26b823f0e721cd43de87fd0daa1f443928011097a08040a685fb03661a1c0c086570679382e2b783610182098a704c0d101fd381e35883709c0b125c35c840b0951380e0f2837e9c030e0c1ccc4df073137fe624825519b937f60468dbc9b0713746c14dfb871a128424f83b698f705cc0b58c7a9bf318d432286a69bef05ac09d4747812e08f2081c8090e8d03f608181b901f937d6632816b19ed37ce01f81f49be3049c21542bf86be0afa6f7c02d073201cc6f6c6df0ef937461ad8dd09bd700b41cc4de9871a017406e83b69bcf0b146b2428b804a359c14582d49bcb1db46f1c8190e79068e24b84a9034637863e08ddf90221c3a6eec59b1b0a1e621c0c3630d820c2c1c04ddb86c60e020d7c1af01d537660f281029baf15bc2cd43fd894203741fe4dd5892e078c6e884a91ba71dd43e3c7c90f8d37460f183749b9f00ec6c480249b9b0d9433485790d4d372e2e78127052537260688dc783ca03ea6dbc4bd1b6e158a6e2c2a3021604f26e1c4fb00a20eaa6e0c09f0996131c126819100491b7e40586de9b7f15fc2d4465580760502328c6550d1619426dec02901d202ba6ddc31b05290e561c183949b7312f46dbc7dd10121f326dac5931b6715142af4db187060e726d7c5470abd36b633884ae9b5700dc03f4da98732158c6d3c77f0fc31ff43f04da38ce2179a399cda30e651b4e36987f90bcd3696308815905a91e3e3c78da390121dea6d0c01b002a01fa6cfc4e100660e726cec10d0279366e308815908e536660eb81b3094e1c5c40c87be9b2f0e242d8810d08411bce076880f10221bca37fc7e90dfd36560d987b510221c626c9c62d0c6e1a9a6c8c7090f9220126c7c4111b1b15f42d44643837206dc139869b05ad02162bf82728107021400980828acb18cc32186a685930b242b0c05f042912be2b284af0ac116b66c481408b4f169c34685ac9b1715142b14d898232045c0e743fd8b120ff2138c36904e135e625085890801001e00380031af11cae25083fc8db71b6c3954d878d0e166c40b8d8590321faa3c3c8090f1d1b2636487868f23202439947898f121e426c1c6710ac51d7e36d875e8f471b4c3d14d81800e00046bfc4f507511f6629086cd8d9a1f626bec521096a177a3a4c6d30e911e2636687889af7187462c4d798a8a0efa6bbc3bf0dae1ce26bac78f10121f726b9c3db19c51e56356859a84db0da413646d78dae1e52391c8090e451d7639188090eb935c63fe87349adf13dc29040ef81de35b63e28d6b8fe21bda6b4c15302ae00926b3c15502a200921bfc36306fd359603182149ac71d8440c880c86e70d6c1b94d6182360a4a6afc07b00fa00926aecd5d1abe0bec171894c9abf357452e82e112c5357617a82dd05e6254a6adc11b1ab317141494d5799d6164c6744d55998a164c661439787060e5a6a9c1e306e1) (q (ReplayFast.packedGroup 6 0x802789c5891e253c7e09a81d103493c7632e86769e133c240d24f1b82a20b423cdc79b0f893c6608d828e9e2f056423a4f15894e399e73386749cd31abc7344f1381ba09ca788c1b101d93c3e3df84a89e1b00740a04a798cbe197453c4e6f81da39bc0d24f078612376c345868d1e0d3c2e40a81a69e131c4c3b34ea3830e197c75181a68ed7136c6d846d7848609c225ec32709261dac3b343ed8d9a12f21f5c3ed07d613d436b83c09e0f081413981c705ad3c16286806307693c0e0c583249d830d5c7604e7381ba39ca780c0af1dff1bbc3c24efd847e012477dc6d50e7117f609885fc9df3148477bc6cd0ef93bd603281f70a2208da76fc3651dbd3bce6ef81a69d0f078c7434287848e0a1a778c7b50f813bbe1b981a71ddb1c4c3ba4ec589ce08cc6f94ec19d8a09041bf81b503723b02143c28700493bae27385389dd31b0c70146d1828e051414087490da13af60c3834d1d793b9e6b5871c8fd71fac2cc4e5b8956396c0bf47e58dde1f92772c22b1cc93b8e30486a69dc315d41f54edf8cce0cec76ec5c90d4d3b6e361837e9db315d41314ed78d1a09ca76ac7751da71f1c25546d78dae1c7a768c05900fd3b3e2a9824c9d9b19a419e4ecb86a61ac41b94ec983a63b1c2b9c34d0ae53b1e35784a89d8b0904344868d067a07047534ec38f8a1fbc6b587bf1bc603042b78dd79bae200c10f80ec9d833a9c34a833c9d7f061c75ec65f064d3aee1b986771d731fe43b74e7b9cf6166275bc4ab1cb605f275ac6cd0fbd3ace7058de30de13ac66b382d69d5f032c1f645fd830606922b9c65f030e0d7435781d7092e1efc3e087611bbe1fe41938325034a069c33b86751aa602342a385b30216157c3ee879102061f3411e82810bfa15cc3e74ead88163a1a755c66703220a3419f4ea981a23a9e12082708feb1fd42cc4ea59bbe1c62751c677102b1c5440a4ea1831e19941934e9f831e124a74ec05704253a6e10982d89cd339a425441af835e069a74cc50304253a5e0a5817c9d2b14041fc4e938ada0faa744c1890cba124a385c1d71d1119f605b80fe8b3b1c2c3dd45978b3a19f42cb4e9183aa1aec1b94e8f81a209c2746c6bd06e53a2e01b81f49d1338146f081a69d0f1af41b98e859ba612a2741c4e30a713a063f7859a9cff39242f447f58eee1fd273ec0371c2d39ee73b84aa8e131c243ba4e79895239de3e387f29ceb15fc1384e738b1209c2738c57504c939be6b587109cdb00dc0404e6b8f461e0272fc7a11cbd39a633b8e678ff21f02730ce051c5735b40764e238f061c7a70cc03f1c2f139c0fa4e0799b2328c665839d188937de0298055039d37be36a871e81df102c0778e049bd706cc3ea4dd589c2392a6e2c0c301d936a635784a69b3315fc1374d7f8ed21f2a6bec1270b9e0a526bbc0a701f9354e33a84dd0ced247e0eb8e60829b0d940a6426b86d209aa39dc1eb0e75208e70b821285170d9c1454821892e366240fc3831b51207626c8d7c857707a415d481b86d2388a0d1c1d7034520661c18dee902300ac6fb480f86b63752405c02d1c31202604b8d7690070d8471542e5923e0b923fec35b1c0d1fc61c18dea8e8f152c3a346438d8616a20ddc1bb0c851f261c28d7e8f7b00cc6e2437586b60dd2131c36104c508fe0f5823e847b07ac11e44a9892e12a21d3c385074d0eae1c283aa85830d7c160420183d208020ffc1e903fd080e0f4820284cb0d84132426186c209821dfc387077d0b0e1af82c2857b0d7c15e428583da0a12141c1ed05051ee61ad8d5286e30d6c1b8436f86b60dba1b6c35b06d91de60198396883f0e2420f43a9870a0ea220ec3890839123e24c848e8927126424943eb893a0faa38dc7790e351dde3bc87768ed31de43b4475b8ef21d6a3a2c7790e891c2e3bc870a83671f240d947138f921c4a3cec7c90f391dae3e487b88df31f2437c47098f921c22008c76b00211bbe3b586ee8dcf1dac373474d8ed61d3236ac7bd0da91bb63de86ec8f4b1ef43d247ef8fe21fba3cdc7f10f351d063f887408ea3200c3a847a990061ea23fcc811101d1ed640887b48ec720443b147cf90321f3a36cc8190db11ece40c87b28f3320643cc476190321d823aac8190ea91fa63f487f88f631fa43d8479f8ffa1e7a3c9c7fd0f251bae3fe86ea8aef202c2bb47af90161eba3e6c8090f991b1e40486c68f4320243d04687903e1a1a40bc8230d0d1f9e40d86868fab208434347d3903a1a1a3e7c8170d0d15de3f38576897b1f3c25e47cd8f9a12f2390c7d509791c7e3e984bc83671c7c0d9471d8e3a06ca38dc72103651c5e38d81b28db31c5c0d940118db2004236ac6d500211b4636880108d9f1b3c00846cb8d960042363c6c700211c3e0eb849709521f04408870f030e0694407865f0cea1efc40c876105460c961ae8324864f0d74193449189321242230c49b08c1118e24d846287db12741f643c1870e0f02210c3890841129e24b84a68947125c25144a5892e1292720c1e31c81379e2868de69c0b07847024dd18d7a37426b2c54b1ac938260f28e089be3173c6f84d9f8706367a6e1c3851b8502161b4808484df0da41374401894210021e5c38f07950fee25083fa87f312841fc43ff89420ffa169c36705a50b5e1b382d685b30d9c16c433f86ca0cfa19cc36506710cde1b283368857) (ReplayFast.packedGroup 6 0x390c5754da380b20ec26c0c6b10cba3aea605c5451813137c5be45bb8b76197c1414bf99242129a4d8cf4b13612fc635f865297d73bdc28f4bdb89b62f2e312821d0a412ef602881fe975f192429c4ba18a062bfa5bbcdb91f212dce15581a11b392d4e07480b482270e240898b4d81161b1a592c08f16492d2627a804b07512c962a283be95ff0b1410a4afd89ee3c82579c2c505252bbe37b813a95db18447a04ad78fd22b1e14187bd069a179a521cecb0db21db2513c1d51ddd27d60b58076910b003c141480b8a8e158a3a6ce250fb61d2e3c183948e430a0c3a68720809b07a4048804d00210d161b2836706c628945138345131d1b6e36d87848df708047c687288bc31b1c37d42e996ee1f8c2b141fb96e62e6c0fd825515dd07ee5728b9306ce0d9414884cd06d20a3c010824d10162c242d7810515fe1d2c0fd8b4d16a62c945a441fb8552151c0fd867116d507ee00381e906ce0da41b189f5148628c444281fb05d21f343fb85e090172b94584836506ce0a3c14884cd06d2008412685af020a3d945c98aff0e962dbc405825515ae2e02405c383000e07a45798aed046208cc2a38ac710162bf256bc383000e07a45928baf169208c4119854715ae2f2c405c80b09ee388a592c03306ca0d8c1558671164a28f452187fb068a3e7257fcaff09c213745ed4aff86ca0d9c57f84df1f0e302a5becdb11b4e157a5bbc7831b3d2dce1b283671f0d2d662a38563069a3592592c5b11b452bfe13a8ba095cb0d941b38f188b3b187c2f2417d8b3a05f23c5c5930a3d1e2603a8e2f0a3d0c5e0b6813a800f2c947b18317000e2b3c0148aee800f0c5c3c58007005a2b3a372c5471d69001e7de83d7164a3e5c5bb8b730dca0c5c0038b7d07b62dba003c3e5000e1e246c0478b9ec62c92372c317164a3d8c3728aff00522b92372c0031f762c947cb86e507b60f545fc8bf118122fac1f28d810f161e4c1df854b04a22d62372cb251ec62f6c0168ae4862f2ef418b8fbb17161b945c94fbf811e02ba372cb25044e3d8c10c8fbf0fb61b947e08b6f159e2d94025807702d205cc584844917093f065928f9716e53efe592822704323e5c5b78b7309ea135c2908b650c4a187c5c2844717353e963f28d8a8fbf3e943ef4eb58a3e3ad42af4fb38f120efa5ecc7390dda3e0a5decb2506d20d9c7264317964a3d8c5678b2506ce0da45de8fbd164a0e4c7dd8bd90fe23e5c5b98fb307263eec5ec87f10efa1b3418b4fbd9f762e2a5dec2191c990c5e5928fbb06ce0da418b8bbd1c990c5e1b383631eee2d941138613062d3eee592836706d208ac6c24fb98c7a14ca7dbc02d1b6237b403a4fb5844200b43c2877d0dce1b3403b82ef1c491cce3998db09f6713d41b383630efa1b34712861312912f667d98bd909be30227d9c4d709b62f6a7b1c2291ec53ec63ab87169b2336440bc473d9ec21cf44014faf8fd217927d6c04b00ed3eae30f8a4e9f5313342f74bdf803a085a5d0c36506ce2f7c7c38ba09f4f02340574fa58d9a147a7d1c7830fe13e862aa80a304990fb61f685209f3f151c3e64f9d8e0204f27c5c54b077d3b4e1138df28eb33b4c3ac4e4582160a8c3d18e4510211e8e26c82a31f151e363d1878c9f37136430e8e30977b089c5de4f8b8b663e2a7ccc61d12e13e5e1b383691f2b143403182169f2705cc03b4f918b26157a7c7c08f01653e363c18db09f1718742f2474b86ca0d9c09385cf052d1c962d9810b1f160a043a581030e021fdc392813a9f170bac1768f89827639142f24f878b8a0a427c2c34514793e0e04680b29f03151c70e49a186c60c4a4c9c99313220d1c4d04f7f8c3a293a7bec61306253dee27a8f7980960eaa7bbc4f51c493dd628083b49ee718845274f718b7a045420f4f6f945225041738a3e9edb16cc2f24f6b86ce0d8c1884f69806e3d9e27581f49ecb0d941b38291051e130c00b81f49ec70d9c1b48057041d3d862b785989ebf0d7432f87ce9ebb3d7451f834714653d761a5835114d924167ae8905152210244834905881610144824f5d92122a4c2038aaa9eb72654528834d146510a626483b3085211da7acc6bf0a62169276ec5cd1db919de32f86768daf009406a86d6841309c413982450412134a7abc1b90e553d5636386fb02753b860658ee09ea71a2c34d85a49ccf197435781d71d8e0d547334f51809200b403b8ded072d3c563578f149e9f033406780249e9b061c32f83249d4707946e7c30f0d82376a63ec34d1d451d6e3ad87ca8e231fbc388409d813a373a61bcc3702d631f2798cf3115613d2e20289b69e9311e4240847b08de25a2092c2ef02493d1e17781490bf20b027a2c96d1e87386c54d4f4182b211da75bc1dd1d6d3cfe0ee817c9e7b3cec54f848112d13cee23d847d12e13ce62fb8628824b052479a4121824a04840e74f37802a006c0404f358d6a07742408eb69e671b0c6c74f31880a2a52796c90b1e5a2ac2797c4e11b6239242ef4f2d88162ab2795c7630edd3be677c8db09d1b078c7464e9f8cca3a7a3f5caad1216101c54a453d8f9e1faa29dc53b097e14f26ebc56f01821c343888de31ad61fbc6eb41af83a61be438981ae9e53030c0e984071d8e3c9e6b680ea9e4b053c2ff81b30eb20afa773cee701d53c8e0f0849701da1bc46b586d90f8a057c2554f218092))) (q (ReplayFast.packedGroup 6 0x2245f188c71faa09545a54ac189ea13dc2218fec80f301e403b81d3008e01147ee8462939313d427b89c914aa2b042238fe6958308b428882a9034527262778a9309ea13dc4e4422d89ee13d457b822d1fe213bc54989c996620af611387d0845b2bdc27a84f7045a3fb415e8fe70c8213d427b822d1fca3fb23efc2310a2f00dc7b142bd960a00cc27a84f715ee13cc27884ad096a13bc24f84a11c96186c28b87df006636c43c087e90bce392c16d84e9093e12542508e43044e27243e9875715322e9415e82c513812a660198db10ef6040c08582811e8e0e6a4e4c2270cba2722274c49f09422b047218abc845b13d427b822d1fce11e454c422d95ee13d427b84ad096a13bc24f84e9162e0e446f8843f0876170c7fc8ff1085600cc082801d1b620e6c6fd877b02d62cc456e8ba5020608b2274cbed09d22bdc27a84f709de01040fa8f7f844e3bbe5498b309c731b7c37e422d9dde08b25f6c4ad096a3fc42288ff9021a00cc1cd8db10ef61e8420f8be988fa292a5f3c12b03452bde2888af703452f1e5d28e4316512bde57b84f509ee3fb452a816d0d3a1444347865316a318944b84b17893e128459b8e4317cd2c1628881a295ef1a3c24f869d0a22110c7e44acb893e128456e8e4315952a662e984f509ee1a3c34e85110c963dfc7f64a93893e12841d74a55893e12845da8e431655231e24f84a115ed1f7e1d78b30845b08b471c47b7893e1d2e3a58a5512891d2e23d848112850fa658b8fd51609068e5c78f9f007a068c7fc83e909d60f7c58984db163e0f5c1ee8b171632164c0fa82190fbe36d21f4c1a31642068c1f48b8f09b23fe47cf86a10d1e0f5c1ef83dd162e2c4c58f85a316320e1c2a285930e96127c25081e9118e2c0c1f28ff68e971d2c38f43e9893e16c42d98b1b1e822c320d1cb8f1f3e068c26b84db07be2f720d1c4391f3e2e3c350868f0d3a128422284510c960f742d181a318062ffc5fa861d1f9d068e7cf81a307121a74228868f088a192c5c786a1039a127c0de84a107ba168c1f483af076213bc02c825504a204044828bfb17fa2f1c7fe8b5087d32f945f68bef17d2164c30e8ab083471a74228868f088a192c7cf8b8f0d42068c22f8459180e30141ee85a317ee0fa42c9861b15610fa66028ac5171e1a8434784a10b462fdc2c989b715262aac552818907d220820d1c3c10d421a3c24f84a1153e26cc5478a9915361ad40c481a30806168c3db4f9f87822bc2077c1e101dd36ee0f584d71f3d2dde149833e94f305e4390c70906e1122e08a85bd0e410f065858b8f172e135c1e08fd5089e10e42458b77171e0f045cb844f0916403c53c84d7006236c43be86cd0f021fa47ea845116b618742ef8dbb09663e462ac851c9b77135c0188db10efe1f847ea83cf1f222d4253ccb8f172e135c01883c1089e403c6d8877f0fc21e14377877b0f220e0c24584790d1e125434e81eb011a151c22890051f0202bc40f8f830abe1f34325835d063629e40c3834d03a6163c2c884f3034a1c5440b448b8872135c7ea84bb0b5e122c0188db10ef61e4480885b10b7a11445d68b5b023636ec7c0501189ae00c46d8877f0fc23e441e78bf4a01f10e48079011088a2ffa808c5b108a21114603448b8872122c5ea500f8872135c7ea900f16ef2d3c7f88bd503d6151c1c48b77079e2f4a807cfd5201e0e0c26b81eb0a8e11141cc877b0f9a13dc27a8feca01f11145ab500d9dee3892805c31b073940261c1854703d6401e7118398a00b151c0f584d7070636c43bd877f0f9a1f84289855ea00708643e850018b6217927f4c49f094213dc27a8fe89f8b1e143778fa69cdf046c0a043c196160f04227803116e1122e2d8848a87830f045cb448b88a22f821e0cb0b078211445ce43c1878215145bc43c196f21a3c585844f0d4216945c78439014e07340de84a116e2302c1e0859300ca3f145bf43c1811e135c6d88c0b0ef61e143bf85930f0e1bbc3f08b83164a0f047df80b31b06122c06181d31cdd3ffe27b8049043e07fa7fec5b10ce238d27fdc1e30d7a0dd46e98e409ff3127c25084f709ea2c0c7fbce4316292f8e24f84a109ee13d45998e4317c53fd620d83a50d8d3fce03780ac9fe3127c25084f709ea3fbe5978e43179d3fb624f84a11672390c5f44feb806a08b47b14fe9967a390c5f64fe7893e128459f8e4317dd3f9624f84889fc7171408d82949fc308c47454fdf8f0a1bbc0594ebf9f063bfc70047b7893e1e4e54d840515391da602884fb07511b3e3678793164916ee1bf8318809b16cc37b84e107060a8c3de810b0bce17940e881890b760a0c1408491069a05243db87bb0eae1da438d8f47009a3afa7eec7a90e2d3f6e0a581dd08fa1abc72e84a69fb301646fd4fd7893e12846d146d38da61e02577caef0f093f562508fd3814615541e54fd18b8a0a527e7cf311559032637f87810ef1031e06380c90d8d3f3624f8f409f97376c6ae4fc98c9a122276cc0cb1db13f1e16b82909f8b03ec20b4fc39f2e12a27e0c703026d3ef63d7877c9f771bac3704f9d8d72102c7028f979cee166a7c6c6bb06dd3a0674087729e87184c24f84811e853d8e02b808094ab11fc52a4f4b8236384a56bc5b3021636c43bd87850f02040c37b8ad69e830e446f84eef85620a0275dc49f1d6b184c2444af795ee) (q (ReplayFast.packedGroup 6 0x37a62ee813519011c3e357870e9ba3390c6f4826c81b30ecc06c826c91fb3f240318dd091eb1224216847691bb06446af48d791ba23d446a82e311ad23d617782fb11e9237647e8a4f05c223727ecc05508ed3f2603182129f5725bc7cfcab109022aaa195c32b05293e660ee84810bf2052435a84ab0f863dfe383875710020afc0bc82a30c513d3635585dd0c513d262fc81491bd5015e02b805505b13cee35a81dd090212aa79cc6db17493c9e016881e9d2f11fc74b4ed583c63b52792ce5d09553c5e0e380fa9c8339046e987b89dab1af476a87b89e1f07946ed4ef980623bbe27b8bec9d97012c7db40b580923eda058c0b5000602c2756c0591c5939f66f687f0924324842554e5b81a209b2710c1b5038203ea70dc5b31ba937ee0a58eb69be301641d94de58b66042c1414dd18b122b0a6dac0311b2b2fac6d84d8b82160a02231c2c508c62bfa3ffc7ff0c512fce26184bf058a2bfc00e829689170e242454bed89b63be2392c2a90e490826710820897c7126c7924bdb83ba396a145c4d10515207e26f881e8b3b13642ce4a9f83be2a7a5e3c4df20111e2e26b878a96a700a45a9473d8ade1cf25e2c1d7034d1c3e1a5870e974f137c1ca47ad83c21eb25d2c4db1cb12dce27b8bda96a300bc5b94b4b806236c259ec4df1b152cee26b8db4967307847564b378d86376a560c15515812bf610f8afc966b0d347a64b3383aa3b2a598c1d71d8d0e661c183988e8f07ac3a347b98d7a1ee2006c00d16752cb60da81c101fd2ca626d87f0964702342a3823c962f13846d84b058c223c5a57bc4fd09fe1a9a15fc5f9057d2bae273823695971a6c34a85d11299018603083b0885300740a98428958714141d94ac184160b5a55ecd1b157730ac0748c52953f0db46f28802952708c40414a5589ee07fa469c2351cf9231e76e82949153128406981ce907720ec269480f83aa077c0ed88d288bf11ec22f47d38b02134a3d6c0c108163c9c702467d8d7a203a330c41301a6188e0f2867c89d3075c0d2448f83c2101c763445f8d6a3ce222ec7cb0eee3742218cbf31faa2d6a140c5b305010e9e2268511074e068a20ec4591ee10e9e20e843708ba12e421884db006636c43be86cd0ef61e84364849f08be05ac5708459021a0e9c54d445f88862e1a1d3c1dd074201e424a869d1e9205ac23e851d15c22aec1d3841f0ada101435c85b50b721f3c787445d888612e4288843109b600cc6d887850dce1bdc3bd800d0d1e127c34e84a112d225ac4b3896d106610dc22e8105021a042c5ff8ba71e761714579865288bb0e941c28495026e031c36381d703120ef422e8ac515c62ffc039845f080e02a4773445d892a117422c8ac31b2a123a218c4430972127c5eb8b05083a2b6c0b5896908b210dc5ea441d825e00321f3c5c50bdd013e275804e875713ac01e804f844e07d2006c51103462cf41d58b3709720f9c5978511118e136c6d8877b009e2ce42218b3f0b62107459987850dee1b241c280790a8a36ec3e68b23001a1f241f28b3507ba2bac5b9824f1659107625c838500f23f545918dbb16790f9e027844116710eae0278b390a2210bc59784db118e10bc597849f072237c45948431167e0a8c2d984e8809f013c3d68b2e809f14440d18511118e136c25c8abd070a01e424f8495094236c43bd87850f021b243d086f70fd21ec454987d3166e116420f841d11522a3c54d83ab0b6a1984063804f07ce295409a8a4687cf04dc70f86230312075c0d986d90faa1efc1f384a88fa7127c1c88df1086e1f4a549c49f021a042c59b8f411651295625c849f0a2226cc23c868f0d3a116470d8b37086e192a4e4c1351495243e1188080918f00cc0d147d396521e8c59f47ad897211e4347849f0d3a1444226864b0f5a2a7c21a8459166d1eb659f861d167113a675a8e4a8973128424f8b751c862c9a25bc6411fc90c5e24f84a11fdd08b61548faa8127043418b40798a2213bc27b84f500f22b2c7ec81a309ee13d403c8acb045a13bc59882291d1604bc2618fe705520aac1518a5501262bda097c2291ed101e627a84ef0a2201e423c812f043212dc6fd8b74896f068c09587d1093e004c00e81f5098613ac246c42b08a904be27784f709ea3bbc27b84f5025e2bdc2468a5500f214440d1822702d6248a246c22d0a220a6c0d1412f80f211e427a84f70d1e1a74288812f14aa194c0b98b5088c70074149412f80f211e427a84f70d1e1a742888b0502d604bc7f3864b1f3104be03c8b0509ee13d40b584ef0b8a04bc2758463007a07d41138b2688c7231c0d08f7f121d04be27b84f509de2a4c049c6a1039a2cc45e282c505260a4400e832904e2085a03cc511034613d427b8ac11fce3fb44e48ff1005a08b427484f3095a12d42598495054636c43bd87850efe1e8437b86e70fc22bdc7e68b170126043420f81370842062403c85150abe3fa2049c4f709ea2b047f3822d05462bdc7e68b171fda27247f8802d095a36c43bd87a1096a04bc210816709ea13dc7f689c91fe22b047f3822d055604bc04984e902ba125427984b5005a12b46d8877b0f420a8c57b8fcd162e107c23187ad0e361ea43be86cd09e212dc25c818d091a1b1c3e9806b0c363fa42c8852495ef127c2508bc6812700b42568db10ef613d427b84b70972011436380910126) (ReplayFast.packedGroup 6 0x437e86f83fea1c306e459b41a985e606a22e1c7dd1b5d072686085c30b7e072423950df838e11da86ec57d0e553b4606983fe892f126424b8aa28c1313fc30484d2807300e4768490f806e243a2cec2a90b39436e3648f7a83171e4404a823f03161b1a86cc02900e93ed627b80490ef63ed43918f20a1af0d4c59c4e9d8d7212a22aec67109ba15723dcce8b097e3a720f1c1e30f711c5e084810702161c5a86ac3670c0e1a9a867c063219d434e296852709a543464a0806f11f1433e28683b2a19b24340378972a197183423a50c9898e130429c50c79dba0a42862c97d00de245a861c5cb0b8e1a9a207c40f0f3f1e7c3bf50c18b8216fc35350bf845e274285ec6bf1b7d39c60658e7097770d4c2744bb997762ee40e750bb8c06180426950b98afe3d6285bc605090e192a85ac6c11e1d42ce35c81e1081612aa858c60508e91c861798720a15f142435350ad81d23162855c2310fa128262b6856f141142a60ef8372a077132481d50a7876a01743954d578d2a1a242d247f59aae338a1d3c6950d1216a21b7c3a7171d04fe35d87f506dd04e609f800502713f0e35c81d71f8542761c6909c951b1ae43578a8ca14b2abc54083531369428e0158db0a0cb0764832502d8c1240b2544c6b315113fe61778ff89d5f15d475744298c1210a2850c02d162d3c763088f1c9f9314347e44ff5870a3fd2368c1490da13f6602c8fd89d233a447fb48fd8a0e23f284fc4770911427628284d2a137369c1ca4fc580623f146d85099a0f218843128d32a12f005c00e80808e131c241b64e7f89c200cc73f4e1b8062386a84accd519ae307c644821f1dc1424e78b82d69cf3141c10845998d7239e42cc509193b2279c1808922a11f307c66b821f191113f627e908d89ce14da845cb2319694046808896e9f17025c7c54e7f9cfe36c2844c0511bdd421e086839aa10b164c617508380160e6a840c5b10bcd41fe35c8fc29dc3279c4f18481124526b60198dd4891707ac18e848a923324644d64e918d723e5a740c6bb1d023a423cdc79b1dc1404e809848894df06240c38a6e935b412c4d644e9831213a283bca8120ee2a0a83ec6bb06e941ee23a8f3c94bf29942028a5e9cef39dc2cb507999aa34ac30f8d2ea0ef101453d4e7b8d7239ea746c4811501374e0f186bd0956374c7465075936a120448b4919a096076c0ea8918a0e702dc1f05071884a1222837c12708a9407632e8189092135fe08e85d092432cc46bf8ebc88f711e480e445f8d6a11ec490845e857f0afc0d683249207101c53d48f792060d5447b506d9afa2bb2835c051040141a63558481094d419e17d84811fb940d681a8ebc935f0d241a589aea03b407479e481586aa20520d4c135035141960ed81d111c5415e09a9056a0c7078c2555061881625ba82fca3f05f62572474c8e906a20d4c47048e991d20d3c47d505da0522aca82dc34b134d41666ed81b705ad415e13b8f08a02340444b65055848e029246ec19311b9414e118822905ad414606983fa95131ad435b8a88a09f00b46054ecb89be3b2a826c42508e5412e0f181d703ba2452824c54f0499411e5828f3ca04f13948134f17836e3c5a69cc29f1a713d166a38c79054634da79ecf3d1e8929860a5814914c10a2e560828aa03b407c80e49a986860d3c1a889a8935b257c0e889ac85eb0c0417a8940a08b171481b4eed816e03f20d4c34f06e23bb40d4504384ae0cec1265039823640e220ac0b7082940e681c8f4ea0830d3c4dd503f89be3eda81cc4d105251a8e35186950d421a3481c503d867e0d6204dc5c50e69026604d8099039d037e009801501bd40ee02e83b2a07338dc10b50379e0e1152565c443085a2b2a817c1b7205d40d66b18676a067136c7db4fe7826a074435585dd1fcd40c66be82d4902b19740c4881490430624410500585de27b26c8d005178918ae2fb814b1b2218aa808c40512cd3dfe0a485f91efd0dc60ea834f06e1162e26484cd0b1505e609a834f03a20dc43b887750e0e1c4c0bc4815834a20547144fe7829217e4808415585aa0b4c0aa82129fbb1abc09a8fe68e2f3f7438b502f838e03fa20ac41501f940b62118472a0531aac0eb9028a0570ecc576502986aa40a27f3c1d1094e1f0c3e087071bbe05e67f38178a053177480c84a6901b3d7c32f834d101a19d2784cb35069a061c784502789fa14ca812c3091e1d1f4e2c287d294f30bcc0ed8a78a047121c8114a79826a0d3c53c502388464086239846f02ae0eca80fc391071a11ba783c3910b9e134a0ddc3091e0e08140dd501d9ad211d280dc0df039d128e2ee86b5094640663e187c110021fe4314867f1c51405e20a85a6a02b07740a484a4a02710bc23b50119b2218a272ec021003a037a252ce5d0949403e0ac82d882ef04d41aa8b310f861f043838ddf02ee06b42745009829e118271ece3d095140166f084a69bf71ae46fd4e4186a639027fec1491d6d3fe60a482be8d971b7c36547b98d7a3a143dc47598d6a07743ac4ff78d7212aa3accf4709021d627f8c48115093fbe2fc82ef0c551c860ed8135069e1c840bd4fed8246073a7f4c66d0f9d3c760ac82d6977b13ec5de432b82460caa3fec1d506a61ff23dac7b50edd06ae0c48f0b1e3905d609a817482ff192429d417b82fe06ac0bd4fe7835a06927eec757057d)))) (q (q (ReplayFast.packedGroup 6 0x21f425384c5114a1ac444144c589a213142f780190046050443e84a722ba21441aa8fdd026a13a418488cd1fce2242274cc7f0bba2332253c851107a210446688590d5e07741aa8135094e1f046ef84e9119520f642885dd05f620fc41383551e2a197441e488390a205e243fc2f70606293a43bc1e11c5521d60688fb090b70d3471f4857871a0e442fb85f922bd0e3e1c6838f0806101482888a690a73ef41cb4851916621444558479203e20dc4598481117d214623e8836909b1974358867490971c0c1cb4849838a1a9a421c60705a51e3e3c78b2490771b047014839932626a2410c6af104105360a6840b1d8520c63578d90905f1b041be482d84560852382d0db0ef5133e09a884e893b137c3f8445f89be157c6d387f0871739f403b43818d261a24327429789f641aa129c411071a0e3c8a741bb852e22940689151004600641c6839103ca3b040a081bb1dd20dfc1bd868d0d820b6c747823904a60e044288859104e216c42b8855080a133c2ee81dd15da117c429438183ca0dfc3468e8f0472134426286c10bde1aa47748ec107160e0446788cd1bd220fa1c5c3550692227a1c0cec10702227c44e906710610e060eb81e501a245440c38bc51192210c4688405026a38f2129c849110e21dc441834d178906ee00c81e5003e132c0dd8dcf0702085472d8253010237220ddc8bf0682127426884c50bde006401181411d820e2c23c81bb104e210c418865f0bba3c5441f41bb89a213142f78019004605041c5847906821274760801f05f602dc6e48065010206ec267813522c205ec0c387051bbe3c7a267c84d10b6444c425449d816e20b400f80191b92382403284030102220c0dd812510e90a5e14b884e891f076403780ec857f0b2c10a4297914a20948a8838d0722074c76082bf052e123c267888d10ea222424e80c3069604d41ae81870cbe069438687130db2204c0a1814b1c52223c449860508ed123e2628019112a06ec0fa4297857e3b044129151004613441588297091e455c44f448f83a6123c44c8877093a030c1aa882f0312226a417c14906be3a9478f448f83a6061c82b887f093a030c33987cb091e220a15fc82522a20afc0618838857f209415f882f099f06ec8ae42bfa2a2133c76082bf030e20c2267c49d10710afe760835f03a6210c418834d057e06cc3b38b3504ee20b215fc4d1098a133c265838d0722050c0a7883b08ee181442082bf105945960a5847d1d6d458e243901ea2c32224418889d10ee3f9c44f515f90962bb4429515d898a00640fa515b8d120dfa8acc1b91ce915ce598870f0ae5455e443827710b6008c00c8843028204d462f501f8c0a407a8aac2391241454e1a68676a2a316241c6838f01ba10028a7c57d07f135e606e8d78a29b0c2c1be51058616181c16a81b7070141a625f84c90a4e44123adc1dd20d21d6c7fc4ff19fe225727c2d0ed04e1264e1a989929353264c4d48f849e5739ac2104a6d93562a1c4908a6c8ffb3cac3fe5035949612044a0479f869a40d2206c79f081941560c99054a29725f438789d6a293075c734501b8826368a197c553065e093279fc48102920bbc79f40998132406a8a3c35520cd44ce899837ea28b1a242e84fa989823ea28a1c1b90d1a09c289bd1370efd45060a99134a09b181482651118d361a3432949658d8244424aac9650696255289fc3c30aad27e617089f8a27b109422a513b86b2095a5f5c39509ee2faa89cc2311ed13c061cc80311e0144de3f084aea26b18142395133837209ca898c031225f136c27b8d94910b00cc085816d0193032409d431d863a221411f4e578066395a896cd7d1b4944ae06882728923062424850b783ae12a272ad0e7216d04e672a8138a01f1844807500da01a2ca25eccbd91f0144a61248669067d2f2e27b8bcaa24f05cc7d6512580923e4a885d10b1c853e4e10d8f92a2470fbc03051218a5a42ea88fc4c9098614ca88ec2151b0a016c138511b87de0eca836c3890096116400887a7083d3ec610282729de305247d88ff88cf30d542ee8678935f061c1a681a6875b15f41d683fe934b41b46d2449183ae3a7477884909327264c4d489af13490d161598299068907f608181e90b66042c3e686c703fa0a02771c49f1dc5446626484c30a712f1675e818712421d9c201871301fe029c5e251178e1e293a7c4c5b1021a3e22339c35f02921c6a2edc5db0ab619ca513c6b10312289a249c4a91de2124a2d5c57d082216aa88ac6c306f939de2058e771c09444e1a582bea2230c2c30386529f2f15bc35c90b308163e5a887c4c7099a0a540aa510d8a5614bc2694d5189be136c2708d50a217366c0c05109960a3f2478e4fed86ce05447f691078c0e0b52882c94d0b493d560f4804902d23d52881c02f034202ca880c021002a050287fc6bf0b513a0e31e8e82a1fb07340de84a101fe241287dc1eb21f302343634e39827638e403b50f788b2370a844c1e9211143d624f84a121c943ce78087f09ef711647bd50f18d421a3c2d250ef8b62108215fc2e304ee197c2ee82bf0e9e0ab23aac6c30b490afe3aa8761057d43b67e480dd219d3c560eb8f149dcf030477350eb836e376a874c60508dd439e2f685eb09a5161e1b485870d4d439628083ae9e173c2c33a50e383ca0dea4e4c9b5139225b275cceb906e5) (q (ReplayFast.packedGroup 6 0x26c31e8b871f262b2c11590509f270b6c0e5869d05ae2c9c14881e900923e4c19486dd21f22d127c3d057053611445854b9fa0ae3f2c27382db0d2e072c0e2869d007a095412881f516220cf4115829b05ae3e1c5cf5057a0ae2e7414e8f4b16c1415e58582a91739414612781f504e2004c1094fcb83460aa47e5836f17393f2e7e5869d05b61a3c32681cb03ee0b5c8284fcb85b61a740e581f705ae1a3c0de84430ca63f2a828c1bd1f952b761d88adca09b3f5c5ba4a6785c20bec5335045839a072c347849f037a071434e86531f61391e1518e46a057139c1158df2a04701bc0584faf9b3e1dec081810b0b66362c2708d9f15de1e041778faea03f407c019802d1591407e589802b15b5406631e8fe4a01305cc10d8f50876f127c25083b6905b140c4164fe782da3f7601980c89f8305b41cd43b78a020eda3c6c45921ee1e347b84fb5839a072c24f81bd038a3cf44a48bb89d0b12847424fb19e7a2ee27cccf9905ee0bc44ae4f9992460bcc4ec4e61839a072c0de81c51cc13e4601a81409f13140c29b4aa1955e2a844b94f7f9d8a2f9a7a7c2c506293d367748b8e827300cc09c4f499f9a0b627a1c7831749212e019884b02793c9607490f29e3f2f447ea8b4e9dd3127c32484889d633d0c2f24bab893e2eac7a08c0096ff179c25d8d82820343c40e681bd09423ac41ed810116fd3ac60e681bd1d4b128407d8e85882e2dfa73ec3b109492f2656c816b17912dfe4828b7e954311f45504aef9b3e00cc5774e71843e2b4a730cbb915c605a458e4e5f82d605b456a4e558092264a71fc899165112e6024804b097138f62d885b31c572f547e68ba29c131a6c7ac4de98bfe402218ec5b309ba19c42a385e70fee1e44081831c9ba30aa40b48f889b230a7472f8f709ad3043420f4d6789c618fc1f3481d8c3a0e543c0877d0fd21b3440e4b2588162c926afc6e91f052fe6302864e95db1c8c3668afd05622bb25f9c1891e3d2f8e0f080ea978b03045464b2583c21ae47424aed9efa1482565c1f71c6e140c1b740db81b60092249c18903ae124a546c40b03c2398253cc59319c5290e000800b0275108608684208f4b1e943f1483d829220f24d2c9a5219e3c72513c69b0d1a19324fac22717e607d24d4c503114914962e284eb1fa20a4400b820503e9148e29284ad0a45264e01589f48a0b14148574019803241a24a6c0192241237600c8e5491a3006488648cf8032439a304c0190c11233600c90ba9197006475848c98032434a143c019050d231600c88dc8fa700643e948bf80322b2a36bc0190dad22e600c8f4e84130064104409d80320272459c0191299206e00c881a915b00646b348ab803235a2453c0191abd009600c802489a7006426945cb8b9610aa452c0191b26154c873489f8be61f32424c1c31091220e26188829063075c418483986d620e244ec031072d226e1a98a269133086c7da41c9893e0722434c60110d121462118850912f121c82648958d8245321d6c0db0759224e3618dbe9123077c83e47b984521ee2447c6bd1519035600c80d4809b1264026488d846e4252445c35f1e9122263559018910f075c71e48838992411243ec2e31efd05de0eb81768da307b4368486b85b642620d4c1db03510a2e305828a90d31324811417985e605e242bc3551fb92146264902a909f0d7c5f148419ce6374241fc2fb1f310c960db82d884770c9411d8326906f00c47c142bb861e20ba11dc23b0575209628d859a8e4b09b434681b91bb51bc609a817b80de05ea168c2d305a21a2c875462f866e06d48ad833889d30c3c041446588ca3c12268c03309c21c92267c4872161132e31786390d4d13160f484f71f221f3224dc0330935129e34d868d0c951296301850e89373f046d8445d8032199c33490d2871f13ec844438d83ae07540e9890082df056430888f51609008e0b4816d1855007e00c85eb0bda082200cc87d1166007c428801902de22ac01188370296077426784a480470e3c274401fa2c6129a00cc83711721174011801f0996085c253915d0a62006424d88a5061e3a8c1c6449b8046222c0a4887d118a21443588a79109d117645c84a7217245721c8c6bf1ca10e3603f82368047129c011830d22b906ee35e845c8047008c0b788511166213c72088c48047229425386c106fa0d5c011416f906e129c0b782db216a215c4524023894e13440118295220905be8ae883f05b6129c268802302de06ec173888b040a21a20b7c83f071a0e44262884115da05bc44b882510d622ac44481d90182126c0a586d90de222cc27480ec84a71e1c7c5416f90d6220c0fb816102de0e341c8884115da20fc2628897104a22ac060849b110e22e444481b30e8639c412988a69113063c4564887818221442b782650e861f1c85988b29107129c420883f05b613440118869852a210a420c841111521661ad8189148520fe41f885785e621f242ac60705ad2106170887c907f0b6c25388a50d820d5c1be46cb805a0e2a20dc6cb00ed0c0618081db20f90e8e1d1841b1bdd117622e9062907b0774792482789b62e9427a8e2289d32094203840b114e094c45c44c586ba0d8443444a7918a21f425384c5108220fc4289029104d131643e84a7098a216427481dd10791c163828b28907b1aac428885717f23d32274c855098b) (ReplayFast.packedGroup 6 0x24e1c7849f17d2291a006c00d01260324080418589c2391a080cbc1071e127c080842d088a12245db8b0f0882184c2d889ad176504060e681cb0d1e127c0de81c50d3a193c7d840c9812603240808441085a111480f8185173a184c1c783b716262c6c2d88dd4876f184c5b884e11ba22e0a0c2cfe502032e1c08080930c422e72080c69d001a1a3c049864f071e293a064c49f019212240498ae7085a2b842d8844115b61384222901f071e184c72540c98d3a003434780930c9e0e3c5738f7315c5024e21b800d071e110c228844d01262b545648adb15c20404571409388861134228901f086e00341c781cd039606f40e28093176e2ecc5dc8b0f1cbe04340644093886e2e0c221844d08a2407c006838f01260614024821b20122c747308317821a38e20c2c00d08a2110c226901f012606141c78b1d1cc204341cd84df180906162288093071e127c2508173030a2c0c7218b1508b2250a0c2c38f020304347f34093889a11441c78b1307d205a404986fd0dbe1ebc89283170f6e387a006c3b7043208cc11381a3001a04045c784db00660e4c1c181e900f20b6c1c7849515a62afc6f684b9096e2e7458b8fb70ef61e143c0877d0e461e8437b86e70fd21b3452a8afd00ee148428f856f018217e40b3815d0c361c5c363813d085a06145c18deb21021974877410196e20edc1198100876f0edc3e88b70884316c46dd43b7876e068c2dd842108862e741c7849f0b623ad44d64421884216ee3e883b7034616ec5c7838f0d1e127c34e8bd715b61d2c0b58a4f123a192c10f836e8b770edc5c784db1efe1a5c3e8901f1b623bdc2dd4697871e1a3c34e84370c96293c3db8b868b771f441db8f7f0b760dbc22a45bb8fa20edc0d1838f0b761edc4fa8ae28b772e3c03c8e711c490ede27381f50026005c3e88f7f0d4207341db82730b761a5c04d8e9a8d2f16ec77481cb0d3a11547a483148b77184c31f8649203e127c22a842b0b5e0e3c5b88dd517390ede0de81cd09ce07d400987d11efe1a8434785031d3209c4127824506fe134c2d783190c7e184c1c78b9d161626b45b8438f8b761a941db86a1039a0e3c127823309ce09c40fa80131d322c9a1c7c38f0d4a16ec41b868f0d3a192c0068227062a0b1434b45bb871e1a947bf88370b76127c5b08f4115b22b4c11887d108a92b6624f85bb16c23d041c786a51efe2c2c41b81e90056012422a8837173a127c2dd8b611e822e0c2d886a5076e3dfc585810d07121f4412a824f04662bc45cb8b45171e023426b854700f237ba427cf4108a9168e1c18385179d0e3e1c7904d071e168c34786a10b4a06f40e683b704aa3a922d1d0f516e90e3e3528f4d071e0edc12a86a10d1e14442d181cd037a03fc742438f909e13641c7484f906e2e721c7c38f084310b45c1438f8b621a941db8f7f1616043403c8511070a1a840e681bd09420e3c0198ba50ef61df436487a10d9a108420f8ebb0a3a163420b8255079e2de442780fb04e2243c3dc8043001a1f240f483bd07760e8a427c24f076d0e3e2d886a51efe2c2c0868079070a1a941db8f7f161616ec1ec83dd079e2e8c57a8bdd17a200bc0478545071e2cbc11382c51c9a096439d824f169d06360c6884e95973ce414b48378d4a1a5c6b3836f089a20dc221913915a627d68288b8e906f114435285bb0346359c58643e9888611345eb422f845e2e821dbc5bb07d20edc21b8fcd17590ede2dd83b716c11a5e2dd8b60876f0fa43528f7f0d2e07145b68acb067a27d4469823309ce1f440fa901f0026005c01e83b71fa22fbc5908c0316022d6c5738be1070a012c08681a121f61ba441b49f5959627d4053825693eb0fa43528f930d2e0714565833d07d227d41ef825693eb2e3c03c86a515b2300c5808b5b15ce2f841c4803d165227d4606877b167e1c8c6dd821f1e4216bc158829095b3068c275836f1fa2005c0fa8219088637b2565cb6d07d209445658b9d15e20dbc352913903d2068c7ea849f094200bc56c8ae115be0e24086808f22061ba4363804300a22b7256cc36f03463f5425c8b79011e0e1c01781e91706043436386e922052b2e1f486a50d1e06f4119837f173a1a9431f831887d30fa456581a287d30fa4565c2ab16d90fa6352823311a63dfc3e8901f16222c4c2708db10efe1f8458f84e10ce22cf440583e88d4b1a945b345bb8d4a2b64150829f159616ec2288b0e95972c845658be68b77068c31f83410b752b663528f0d05462cac5d88bcd22722b640158bb5171e0dbc10f8049096e2f2403b86e70f0a2ca42268bc2976b18fc2ddc2330d1e06f42dd4b2b9e1a0a8c13a86a5039a072c0de81c50d3a3e1c16a8bc109d63f2c5c7901917722ed4595822b105a004c0fa4bb58d4a10dc5db90f50f1a2ed27e5c6a505463f2c5e05045846e1f427e5c4430a221a948224f879e1a0a8c7c38f93a2722e727c3cf0d1f0e2e3c7c9844306de3f2c3e88ad320a3087c6f64fcb9e1a0dbc10c844d1bdb2e3c5698b71170e012426d90a31bda264a7c9c2a317393e1e15182750d4207342738233049e07d41388013173a3a6e0e5869d0c7e17bc18a84c91d353c3658586a51efe2d9a5cfc0131e192b2e7628bc08d4b415c21b8fcb09ce234c35286a10d2e07343478ad317060e247c38b610b8a114458582a5005604345cf8b6d15e2))) (q (q (ReplayFast.packedGroup 6 0x2b7e1878ade967f0f0439a4b3d80be083a59dc2cf058e08da597c693065a0b62595c03f207103de07b80f102f92c9e02d821496430c4488843698afe0da435f88cd03452c7e23c9046963b0dbc10a4b1b8cce134a58acaaf162a2ad2306cee30c1a134a58cc94505de28b2534ca5112e60b845344b1594a225cc41f8a6896172c2c47c4b13803a36aa588ca7114c62abc587d11315592c364ab9113129d2c2e472890d11b6451c4854b03949e252c7a38a3091b3077446c4b019d1e1a3478746698cd2134a56ccad9182a05b461e460f8a0a0eca305c60f0c16134a57dc55103452be6318863b03452bde76a8a5a95eb16cc6c84af182520352080c101150117362e6866a95d3296c170895c88d70ec46f8846b1b8205f2573c8a711720292571c8ab00c12b86838909e95bf23343264add86f60df40dc8ed6857f142c15f4adb854e293a56cc17302d2320a56acbbd1f461ca20d4c6bd03512b4e34986890c992b260b590a309361e1400586e713252b160ad817c851b0a342694abf89ea29f626d8d949493136c6da49f5802e1c5a4efc1e501fd1e2602484f70f11277682f8a849353046c01249438a8e240e26f909b0abd23f60c4865d1e15231e70a8fa6914b293c8028928906f40d452747f7814205f234ec0550d3a01fa3dec68b0d3616a23dbc19502f91ebe46589488f4f08d43e8479b8a7e0f2a3a5c3850712340a049c8cf01251c7e4ef89e308fa248a374cfa721f61ba238bc3a505251c0e476840713b91bf648188fe8dbf243454b8407155d1a9e19a824c88bb0d9422e81a28d4b2934522840514951a860c9819100491a7605b902e8d2f1e6c59845cfa04a0c24871868b04aa424a194c3291af9017e02f805b02f9049e09385cf15e51a3e2d88d688bdf00b479245bb809608842dd45c389b235ba2ddc169005601da2d6c2a31b15168e3de8703162d161e47e8f851f91159601a80788a3f197c1a68f1482eb07541798174801b00344d44505801a141228ec00d1149132e00684ca8a2f00348634099801a026225bc00d0ac912860068586893f00347f64431801a231a1f2c00d21850f0600690c08777003486a43b7801a2bda1d2c00d1db90276006809c8243003409043a3801a3b7a1c7c00d1bed09ae006826a86df003471b41cf801a37e20e6c00d1b2507160068dcc837b00346c441a3801a1a9a0bec00d039d024e466864e80f300342d64005801e0014057404d8212065c09e400d809a00340d1404d809a0036469800c809b06f40498033171e136c3b5877f0fc207141dc8fd502fa087402685d300f1013604984db009a00340e681cb181a44e45df41cd801a10c489c8b4682fb07141dc804d012600cc5c7876b0efe1f8426d836f02fa303421881cb8b2636ba0becb8f06de07147ea809300661dac3bf87e109b606f40e5807982fa0f9403c851b0c3a30146d78b568397024c0198b8f0ed61e043f4861f0b3a16c403c417d88f207147ea809300662e3c3b5877f0fc206f40be81cb00f301340498033171e1dac3be86cd09b601e41c7851d135a164c2d98baa8397024c26d851b085a2d546d78c0082fb07141dc809300662e3c3b587810fd21e1437b877b0f42136c0068065071e04342d88d9d21de42048438d6903a23a240a5817c838b2de4026809300662e3c3b5877f0fc22cec5cb41bd812600cc0e281bd0ed62e3a0e2c1bd0efa1b340498b8f00f2136c28f804d171e164c5cb41bd801a08d402684030d421a3c25089e313ba10142d489e4824b44642f7404d876e0e8c026849f091206f40e581c5039a2ee4006868f0d3a00dc09290531bb63ed2092c00d03961a3c0de869d1ec60b5c6ed82e4809b0e8c1db8fe517ee0f740268afb163a3b141e0404d812600cc1d183b7001a01941c78fe5158a0e946038b170ef61e143c081030fd20f945ff8fcd07762ea42d9804d1b1626b40928aa287cb024c0958393083211521ddc093086e3f34603818517510e9689c800c87470e8c006913908860034347869d11a6194a1d1c61301260e3c347869d074619343278445085a0e941dd8b1916362c841ee85b115d200c46ea43bb812600341c781cb0d1e06f434e83e5135a16c41dd8bb687cb00340e5868f037a1a745e083bb9bb638cc28b82d6874b08d400643a387460b6c30980930c922e3c0d1807909b600cc6d8877d0d9a14741db800d00ca0e3c24f8a47149637ec4a043a3801a1a3c34e88d30c9503261a981e2812703241ec86a10d1e16a4064809307be0f6487e409381920e941ec809317fa2fec5fb84dd074610d45fa43a5888203221d1c09301920f645fe85b107be2be40068fd717ca11642278b19021a00bc2dd841e81930034469800d1fae2f3c2d1809317c238f41c7849f171e01e426c80c907ca2f4c1ee8a49148e21e457a83a50d2e0f0401783cf17a20eec38f83a30daa042c71543e581262f8426c8079001a3f5c5e785a31c7a0f945e88fd5169e2f742c98dbb0b850fa627d87cc8127113424f8093096e2f5c79e8093096e18fc352409387d211e4226843717aa00341c7868f093e1a7425087b7149e194c7568bcf08b2024c4a146a5801a1a3c34e91390ca51a5e047808d1e3d16ee08685b1071e1e9c3d086f70fee3ac409d44b98b7a0a0a24ac4c30a690ede1c780931281040653e847d12b903261c784a11489) (ReplayFast.packedGroup 6 0x2652176c30305d90cae4e382fb1245020622a8121085500d679b8035212e3e4201ac7d10069015e4e281bb139500d67b488d3006a243c84b84d10c26020c01b8e8b01023d8c261805500ae0a4c19590b5066212646da8b8686631edc6c8432b806a00dc0408055212e03e407986470622103c1bf405781f203cc1b3860700ae2f2419582950662095a487c8d31ed2425c26884550ca23a2c48784c300b20154858842a89a33da426841238246047c5d5829089a31f4401a8c830a76020c07c89df062a134401b892705fe3702493c36321c60d5c5ea44d1862a11544358dcb149e1edc01b89d51ec6134449349df93be00dc04080591745277e1b38035010603e40798455024200dc745808109860164582842a92a70b7c4a949d590fe0b844ea47b798c2336c1518cb88aab3e3c634440f86c60ddc1ab87b6881b301c65140358fa2020c5fe8034871f093c56e40358942020c070803519e6313c66883190c2600dc70b8d1d1a3e2c2c89c8d21006236c43c287810efe1bbc3f487e11f4e32b41278ce31b0619c425d85de806b1f444698035081a00d404189df019a3a2c2608bac806b020c070838f006a320c2508479081d10364758082871f020c596840d06c607941c78e6c881b020c2aa83e301c200d446984a11996311466c8cd70062164c2064555806a155401b8e171d1613ac3284555810600d46e882ff199631140188cd91c021e143778ccb188a00c407080af1f4e021c6518555175900d66f68034939b162c1e0454d8a9a2bea475c0d313bd215e47589cd0816272a01ac8d30fa244e40418319062240bc30380351802019416d8479177a3fec51f8a8712ba215c4d54c0181060c6479b9097094e40bc6008d9d1da130066008bad2162131c6f84dfb98ce342c1558cde9b17362c6fcc033006230fa6fbcc4919f6329c2a388c69bdf164c6964ded81062ff684b80371b2525de4678a26894325dc7cc8bfd147d00d67f5803505b109ae25082c904d52c761dd8b1c806b00d47374dd181061f448394dcd823641ba176c2ed1275126667c8d3318de126466144d19b6a33e46998c6f09a2330a6e0ccd91996137c62280311b6200dc3bd80811ec61b2402c8c89199a370c22b8488881f33646228ccb19a2335c26f859315063fec2074db5843a321c6468c5b09a2326a6d4c4c7098214da19ac24d06ca068c19a8bc89b3b01644874d958d261a243254d939172277a24ac4c90929172e2e581ce936326c44da4d91988a336c6658e1b197121ae435907919ae187466d4d8b989200bc6324d898d261a5428742ff85fe42426b7c65706dd340e30588ca90833f242868840990710540414c3d8a8a240a60acce71a5e0aac6364c0d8616416222ec6bf08b9072e26b81ca89330a8c7d7431d85420c720eac1d50931168e01985a2809b00bc0264c0780623afa441c4cd11052fa65f48b648cd31acc334489783ae36a20a9c153112d0dbe0fb836e898b135c2624c0580563d5242cc02d21e5126624c88589807151c22f488986be3bc20c5c1eb031519e62ee88888bb71acc2ed428d8d5619e20c8c191051930065d684cd09192ffe64c8d0921ee349a5d6c3cb07c120560e8881480af015c5d64bfd85fa25025fdce990026385a41cc83917f522b645682d497f73d745434bf792ba04d44d549779f32271a428c851091125d6179897092b30f942394951849e40f24a2c94512ea25644a8897697eb091c19f4bef88f241ea516c2e705e628b216ecf6f05ba0bcc4a7428d851a0cf20bec12302f92fa6003821b159d2f964f181e313b110565f2841497cf3efc3f28db297cb234c80b4be1832203da4fac9f503e92f764be89e906a627625bbc02103262dda5ebc6bf0c992f5679b9097010206541c74bcf932a268e4d189b8977b2abc4b68a81136a2ef45254a71851e10a414847fd955e26d454087fd14e12c3e4628bce94e326d475e8a7093d72c3c557497f939627ac1aa897e851b0924146833a96eb22ac23949a791662dd24d1c9a71376444c4d14bd393722ad43878a7497a32ad44dc911714e92f3e04f824c979b265451f835314a12f2607c80f302f9183630681a280331afc00c4bc38afe39e25e0c05f04252efe196843096c31a4c5b04821819620825dec6b10e412ee62e288b2976f0f1c2694bb583ee08441b7c00706dd2ece1448310976306fc05288ac975b0d9c456802502fa048c16c4ac592fa248c4f489c710ae278a4b1c38f15890bfe43f82ff05e20be44b142ff85fe293a5b8c15316e10bfe18182ff127d2eae1b2817c881f103c5a54ba98c9a111c3294ba382de12223c4c21f0f112e860158dd0881b10347004b9da07e329a5cbcf3d163614e25c7c9d90376278a5c3c9c713b20b744e94b839e7a2c7c867900e96f333a4610821f1915172e2e58454907f20fc4d14951a2262542585c4db09ae33ea545c95f1d1a2a2a4fcc60b05a92296585890685c7229417182fb13f10b8e171893696eb155c2694b71884a11c2334c6b50d562ada333c33f0cce19a25b6c3c107ca11525b3c69b0d1a193a58dc501219507160e28b1a96c3155c3044b5b8d262d6a495d07102510b8e171892a96b7155c3054b5780f6243a5aac19102fa047c19f4815826a20525a7cda51e092d1e5438a3f0bba2a12587ca7114c62c3c5254b3b96761c5a5a2d12d1b35)) (q (ReplayFast.packedGroup 6 0x1a7c306412382460a4a1c5c02d00920e2a17acbdd17c90b962a38545196d0b7e16f82a9053a31da16fcc81053634ea08fc3a3023e0b7a171c01705290b7e1d18e3885bb187c26c8ba0810b006416e400d810a006400686bf05bb3d4c32685a5039315e446741519ede0b7457440a38666390a006c085001a0d9c421860710aa054416f859f01461afc60685310942072417142df8d7e1174218400d810a14c416f800d0393332c66c858d049e0722006c0850a62003431991151c66028c35f8cc905c6167c22e883885c7336466d8cc90ce2307c20a8cd11b1a433438140a38a6218f400640858146021411b82e305ca3c74244800c85c72cdc0db82ed1ea60b5a042c0a3010a06564ee82f512ea293a042cb37037202140db911506ae1b0c1b180a3032a0cac575824f05c63c7482c82d109121a6c218809b1b990b8e2c682e313d62f3c53488970f7e1e641d684890d863ccc53886fd0806167c45f8eaf0d2e0e841dc8b6111e922fe54a896705f6291237ec8bf0b510eb667b8c2b1a5a300c65743a7987e03a463540a3814608dc2d3908f032a1bf42018b8e8147028c2c6892304aa028a0e4cc1f1806328a051c0a30392095c2088fd30b1a23a2051c1c9032a335424487bd074e139c12b83e1085a028c7e9857d1e260eb486f8fa10a02064429c81ef004923a66658c1f19b2413c66748e391d223dc471494395f22f320e4c58d04a2072237ed1150dfa1634491c24f1996336462285e319451bf612a91148c1300c460445e3806215862a38c088aa31bf4540448d838e2ec2236c2a1055631d21e0c10d18090bb6491895305d9065623c800d046e14c479e8f1d032a25241e0824f0b1a07221e0c479001a08dc298858d032a2a2c41b8f3d1e3a25246658c1f19b2332426f802d06a244dc6d8419588f2003411b85311e7a3c745759115166e1b0c0db902d116616a420183c106ae20dc533819512890f063618479001a2bac11b85311e7a2cdc0db902d116616a4201852909a614fc88a8f1d06ae11e400685311e7a16346c783c11c262e7c7168b70878311e41e08945186a178c6098c08878328bc0cac837122e2c543878956801b06540068f5317e20cac66a419588da00347a98bf1032a3cf40ab887f1ca21b0c1e08dee88db00347a98bf1032a3cf40ab887f1ca215fc36183c108ea071c73a8ea7049e0f2e41c8cc8878315fc876818108da3a9c8184195801a3d4c5f883c1032a306449182d7036e2cdc17f41959e7a065460043c1801a3d4c5f8888c839b2c6c269860912b1072666c8ccb1286328a08fc24909a500361e58019001a07241e586bf023e0e045b3848c823f07241e5852d023e22cc2e2884305bd047e1e5862d039a2e1429680190d7e147422e8d9901260f044218855023e443a1e0c2df039107360e483cb0d7e07342cf83c1070212361dd82de878307241e0871f1e3a0b7a1e0c3cb039a167c316845d039214b400c86bf17d2147470b8d990126005c88782de839b0f2c296848c83930f2c00c81c9001b0f042cf800d03990f0629680190d7e42f43de85a91b0a05545dc864e839b1afc1c0864f0776253470d8210801b167c0fb80070d7e18b400683c108ba38dc46485611cea071c2929106839333541e586bf039a1c7c302864f1e3a271c296848d0b3e072422e829113a6275c13b8cb8839b0f2c29680190d7e33646f98e170fa2005c0138ccb039a123600c86bf172e16a20e6c59f039a193c3008605091907365f4852d0d7e16340e680930aa2302c6674b978af2024a1e5c32b07950ffe27389d08797335427385390a02385c0138015223222cc3e890c90b1a2e5c66c8ccb038e302c66783cb08220ffa723c03d1c2d386e1228e36986f429c8724a2f986a240c61b401b803a006a011ca2f1c36008a721c5530cd538f61b78bc0993f105429d4061a19e0182381c70313c530ee615821b1929008e66a802318d929065208cd080c33c741d780610a120b5a60ccc3b193e306261dc21d043630ea64fc2210436327a491c92313a60bbc4f34e399d9a134a71bc5032239065678e808521c20b9200dc01b032a017a169c60b05a5214e42984829c57139c7c44e1b82e605b46084e1582aa361263dc02d00e5304e016803318252b664b7851b12e117a62a785530399178e56c8c36896317a425885e2986b31ec61a4def960a0b926f6c5d90f99374627b900c8ac33a6400e910e85d706042b090b085c321fc78242df85d60b7c1704dc1882a23e243fcd9b030211bc238850b0ac1055e884820f1f9208440ab90ca865721fc1954db58ade39ea43fc87f1b6a2502195c32b13cd0b8649182e113a50b7e17b82df129d36d643f82f912e10bae514894105d6271a6cec17d05292a2e7f88a8a98033cf477088372212254e43f82f912a52be66008a8706aa26aa31dc63b07822be26c8ca850a362a0a600c3512081195e32b83b497fb404409a89b097ab41dc1a789b0977b41540124af98cd62be232bc6570a0913462688cd697571c7c5624035810602dc01a4b5b8b2631c2325c69f0d22192a57dcd1b1bde34aa56ec36702fa3c6a4efc69b16b5275625f8e5285db293c1768a4f13820bbc48e492791961a2c1be490f98c633b41518cba8c8f31ac1558d2082fb047c0be44d18b26336224cc57b0a1d10ae4e28ed513950cc65288a331242) (ReplayFast.packedGroup 6 0xc2407e840301a604ac16d834106ae159c5e789eb162a2cc45e98b0d090219e2305c0430626089c05b80fd082638840f88f4b05b2182c8078b83225212243ad883919cd1d6e34989508acf1054527883714521a9452589410d6a20f2021c2330085141620a8bfc88d310547988481202110c654189b7154a226c55943a58b261e22163c3d908a9010e05b80fd07b2010a051c3a50146068a021c0431c42089c10c80e11afe10c40f2830906fe1a2416384551b9611a2163c0430862079407d83091b9e038410c8227058e35fa234c33b06910b1e07e84031e2e38840f788b9125609d4163443180860e5e0708219044e250c6bf42c7962a0b1c4ca8917107e26d2163c355149e292c4a0875b1451010e02183d901f9053e014802f1821036e26e84d71a65010e0218309058e079407d80fd080607946e78341082a07bc1ab88b9227a3cf46978b1513d62f3c0a780db13d2247c51942c780860de418481e501f6388478b8dc9085a0794454841503de0d5c45c84310251010e1cb84551c42010c1868d951b962542021c3971e2e38841138219082a03841898aeb06b207c4127831b165e0cfc44182c70fa6362c427816f1bee2b0c84e8d511b62010c29f877b1f6e1e4460d8e1d181d0e5e113824f1cb611e41a080fd08060e5c243830d082620840a7ca6112d2053c4a74397844e093c72d8359063607c423c834101fa100c78b8219082a03841898aeb09120ac45978ba308d2403c28281a30512134c2b383f3158614fc0218d8b118e10540708aa316160e5c7db877b182e1c8c100c4f70401231e65388c7189119fe6c88b8e8c4f19fc3134be580922062553caa70a362a92424c22119951a9e6378be51821027e04f88490aa61a9a716c97d1372146c4db4e1b8ce237d62a382e89b1b131c8214aa39b1a353c7e18aa29ba700443cb83be9b1b2a0c6e98aaa9a9f26d46e989aa9a9b0eb423b4d3b9a7630ba6a5cd511a9e353426e8d4a9a9f135c26c8d4e9aff3084645804919ba30848198ce885d3137417443af88260eba551cd7f1555296e6c689e29043032c6e98a5b150e29ec5018a7f13560d7c41040cb95022a4450589b51546032c5574def8cfa2ab2369c4e10da5379e55889b720ba2aaa6e6d02917a527a62ee8bd28b9727a44e341d58c7e172a065c0cb03a9362626c8d88967b0d8c7108dc9167936466c681bb1b213636556851b1555362630e85de97430cec8948ba09aff26d45058a810ade3a02480c58f1fd1236646c81d9120135ee67d8d35198a168c6384d7999fa329c65e831d19f535be6438c9919360c746424d49807a07d24afc21f1a65236640788d912bd34ee60d8c2118620c7460e4cb9804210945ba4205840a3c4a5cbcc3f18b20a8c62148d983c2236238bcb970e2d32de64d8c5b0546321a640ce75164e09ba63bcc2301d2312263ac21f19253066607821f188124564078914981b339c636829f19812d2e645878d19bd0b0e0a482c291ef1a2c47b49c5981a2d2a1a3c9c3139e0d1c4e241c3838630625dfc689177d11ae02c846a847719fc11d414d8d72053259dc68b167507f615181fc986b16c48364ae780fa2b9a4facf6513e92b7e3608ade983306d403c4827870a209a5dfc695177d15a62b4856b0f991a361be914306f506fe1be837b0d1a3d5a0bdc30302f502960df81c7014919a66658c451946307c66d866919a1304e24682d4903b136440e43ad8d160eb2606c0311fbd3006060888892f330044bc42df85be3d12602ccc919b60a8465c4c01980231cc1528cec98030a9c1548c6292f3332466d82ab18c125860be828e923725e448d835312c12fc63ab8ff891d323a452649b3936a26cc23e891697cb087c62d405b830235e402d4be19af63152134cd9b1e79081e1038268979b30c45dcd0ad1a412ec6674861d19d92bfe00b8af395e6132457f4ba19b12134a3a6c4f7065b136c3a642c7858e0cb40d14b9786ca0a3a5b8c42308a92d86118803496370d945f04af1866e20e2575c3790d892ba67ca80d99ce6036206ac81b1d5603524adcc310542307206cc95b219e12fc06c4a979bea308a213cf8b1835070621381c093d327a48a589e2933f2a5c525483f907e26e24cec99d11c2102c4cf44279036109c06a46d7931e244c3ac899c81ab0354136426984d21b5a55cc1d709552a5e4a08a4f0eb228a251dca25127a1d6451d4a678d6a18a2517cc2119d2322c10f895493bb3bfc59449d3844e0c6232ac00910b10cde01d86551cde046419b49759e0a366c7ca496794a228fc5258e411329256e73990cf103640ec1364959844e379a4aacce9184233746e88c8a8c17182c16c46478c8e338a36dc6db15f90b667a58e13022e0b620e0c26d0382071c5784953920a35224a6c26f103609b434d869501aa046c6bf4945991630847a88cdc86933d6c1a4905b13750d261aa834914ed24fe5418ab306a626da1a1c95506860d444ad4923811e2162107cab3155e101454b405b9f92083c73c805b080122fe47689e50816278a3eac56f0fa919a627088be81b719a435786b91571035e06b80da91ef1a3428748e991f2102c52540a5814a22aa45fc08d0bdd1e666b7821287ef0a3c28b829102fa0fdc2c5460d8d161832381c93d12960d1c49f460d8d261a6c30646fd86c23b9a218c2910b16145a1d6c6930d36))))) (q (q (q (ReplayFast.packedGroup 6 0x11d20bac0350462182c05b8403205e00d403d817508d2019428484770766131c35e8623019a2eb235ec03502ea182c05b8403205e019403d846908f2105483b86a5202226c439086bb0d621af455b450988f21a2c3028f0f038511a623984710a120eca0bac0350c16234c1188175090e10dc3284175806a08c4384807d0c16019420a80b7080610944d88d9302ea11e40e141758f26105483b901119aa11a453186a5029205d2384c035016e100c817860b0c22414a305c60b006a105417986a48c1710544d884150e1241dc03290110c16052c0ba86a485e7105480882f305f641dc7518fce8e1300d475182310bc105d60ed834f0e1205d22f0c4891e7a3352084cc2d01d23472026c1090bc201324a9c96d20c2236a35bc9530d6a1adc5404953955a1af454248ab9502102c54147e59b5608da3c5c02f1b621e1437b878b13891e36017910303421e2e00781368eb7139c530465589b61952381c0091f6d1bae110862502e638c232ac6551f6d1a463f28dae8d1b09644ba425387c6094a32bc22900690d0e1a187028c5f03a405a44d5838e0b54593433791563532189ce9900190b2e64580491841055665d8ced053a332204cc03b04aa02640aa82bb03e209441eb84451c260cdc1898f3d05950c4e65c86930d36155c1d642cb8692339a164c77b15da1df20aac1551e960264165823104aa30847628227043232ec164831304aa33a464584f719d6029c1588afd0e521c8c3c187d716521e2c6b98dfe85933b1412a8ce90132089c64584f719d6135c1288ca503d608c410c861309aa33b42d98e13023a3394164838907b629e453644d588a62552165c4510595130e6648ce719ba322c67484f70dd50b6626f86ca859709540aa8f4b197609546768ceb09ba384c5cf811d19ca11146768cc9053a339c3108a4f15ea19440a984591eea337a0aac25104aa2bc204ccd49098602646b084d5097e1f4470c8e6504a209547098b9f023a08540aa82c999d233ac6768ca519ba3394645839509ee1a420aac035014e34ec6bc8d6f005a01246d8877b0e460c7410f9033225e3ffc3d6897e8133352426a87d11c3200d4732825104aa0ac41648f4b013234ec6bc8d6f005a36c43bd872315fa0c7204cc2550f1a0b2416c868b04a2352425f81551e96403c19b82db112a386404c8b9f03f604ac1ee8657163e1fd46f3875a859309440fd82550f1a22546a484bf02aa3d3c16582c9173e208c7398e13023a0264317844507ba442c58f89528c5f094412a878d112a352425f81551e9e18bc1a4415586fa1a347a5868b02a91e3612882550f1a2c3417f8af119912c363c68e191cca1114328478d86321e3418c860705b11e363e88e19006a399412882551c262bc408e8153108230846748ceb19da329466e8cdf19ca2ca427a869188421dea18eccc31a6232c418e8d328917301414c82a7198d0f5635f864e8133095434891151e9609440fd8e13173e045c08c878d161a366478d894907aa079c04c43d59c26047412a911504a200ec2be84110f7a169c57888d31c320034294844907aa32e461b848a961b40ac331478d9c26046408b8b9f04aa1a4488a825103f61afc6c781e70132366481583908d233b14331c3dd0b4d0a2e14582948917350c69b8c9d1a821e3469f41fb84aa029c1ef81fb04a2122c5af8b6b16860c745c9448b9736399424582330b7b0d9c1b1815116c9122e2de913904a209541b38d5b087e2dac5b280070d220d9c34f836312922ea45c58b5f16862e4c5c08b0b09ee0a6424545bd800e07dc7328237043209441b38d5b03d20d8c5c58b5f16862e4c27b84d70a8e10fc1898b810c260e242de83ec897b1294269418f831e12f213fc66304fe3c0a561cc99190a31046038c8c954732f463282a319f92a3e08c81409513010c18c43a38d420e8a536c5471b7236ba3fbc17d0fee2ef46ce47f782fa0b343fb80248c1b1f4427388d30f5512367089111163911be306846e85af12344ef82d694c308ac7c449d189c63ee2442c29b11091eae29d89d1001911861548aee82271eac0d9811308c1297e18d8358948f08ac5fd40719f7601c21d2c0e9074928b61198e16942705ac09c49e989ce08cc2808bae8dd7189419640b3811a35c437587e11f0202cc1a6880a8dcb135c37249698462010a495c65f069a452248fc5b10b6634f2463c2df08db11b469c8c7e901f203c1ba448b8a8e122a333c2330ccd103666c8c45081a332a427c08f138920fe3618e50907b15b42b78a1288c7130c25f84628ffb164c5be40038b62003c0018f2b1b6110861c4842083c720e43fe81e314d9208617e83748387105483b90111f9e26c43528a890e4103de01a8dd881e303c40e180f68fa7151c11f4793882a404483b82e714be105451690108f13140488d46458c8a168429d4667845608d400643978546379215fc3971859017e02f82be8acf41d44dc439782d631ba021c0431d8a02dc07e85670cce3a8c1ec83968eb725045258a511fb6291a333c0431d8a159c75180431dda104c05b8e21173e0d6411381f11c263d2c127895102a6199c34a8e7c8cf31a2c8a2460b8f262a3a2b3c0b70c1603f420181e501f6034c7108309008604ac16d803f1656384c33c8e030d161a2419d844519723cf42b38bcf13d6373458a46798086182c05b81e501f6) (q (ReplayFast.packedGroup 6 0x1bbc3bd84db043e13ac6a48c19086e324c086821d16f20684811849a843b00b41c1824f190a43ec0348fa6840731d469241cb985e30b410c8c17043a423c2108c311ece00f460c80271cca1a9c3e88c2309b60e643bd87850efe1e4437787e104062de41278c1b180e0e742b08b231f4e202c0e581d30cbe383c06086f2840708643e88c2307321e1437786f70ef61c8c3bf8f67007a009c00b84db09ee2b4456681a101661e3488180b103b2002400780890116395c14f8c1d0b8a3564158820309b2150413187430df206cc076815f1576190439a44d989b618243fe8eb3091d10862e984d90d4e08643e88c23185e1084607825104aa306c70d8b788843086460b8c2d185e1f44611838309ee0e643bd87810efe1fa43f084211b76306c1278b79055629b2210c219185e1f4461183990ef61e043f4877f0fc2108461484bb0b66360c60e8b791afa093c18d839d1835136610c8c2d0fa2308c2318c2f0e8e30641cc877b0f021dfc3f487e1084210e46144421985a136460b84f70b62108460d824f16f219c42ef851b095d1d1e12882551e9634ea231cc3112be326a123c24700490a1e113846303e9082e143820b0fcd1cce26f87330e8d201e11589da81ab090406a47e78492091c68147d5890e43a2367c3610fa9122e1ee825682ab122c0aa464b9a3a3344690822d18d516f668e84f51a010b766178d311a6a349c16e8c70871b307c66b8c8910d2332a1b3c00712d208da1b2c0c117c50d8e1c3808f0d9d0d161c690651229001e1a28b650fce0d8c00383670882192c4d04363868a2d945b08acf000e0d941b1880716d6111c2298b85161205ac1a14007800e16f21a2c36706c60542003cb61000e0d1427b8b6f06ce0d8c567821f1efa40321a2c807171621047628b6b1082001c5b28ae5068a2d7a420c8d30fce2d945848acf17d205a40038acf00922dbc16c8b92900f0d941b183588fcf08cc7b5479f8a0638523c5c29d1ed911860b4846087f7035c1fd476598ae03a468f43ad875a2dd20cbc049132618740cb47639ece005c7e84709922625ec03788e08da7352412b4099816e02622e1c0490c3a43640cbce2f03f904c609882330fa233ea098c8d3185e065c6b382331c8e315c2e1824f1a6a13840988cb3011a27122e1cceb0466391c2e181311a6a13841558e57001e271462b41978da6065c324823313aa3a0a369c23302621f447628d7a832f04c411987d11d8a065c0928d7a832f065c36985c302621384696816b0f151b4e1198e4718ad170e7628c7082633b1463881310b5b19244f4823302df12240b78314826308cc3e888d31a5a04c42d685c318720a8c2d98d9f135a1dec30981030e120c522e1c2a30216204437f8781214233ea2d6cd35024b18fc2738233024915de43f8840826308cc2738131032e331c31f8124832f359c69a41318466391c09881a118ad04c66758cc51a5a234c6178a2d0026005c1198af3049e009c72387d118ae15dc0cb82db03a6038c5ca8cfb172232cc64c8d9f070601243bd90fb020e04c408681b31a4e1dd46be836d06ae28fa2bbc16b19f632642708be4864f138456b425f89be248a0fec21f0b85011626e85b300561b4c6cf89ad0cde19b43bd87850efa1bdc02240c780660e0c2d9810b12fe0e645778e570cde19b43bd878103a2065c08187e90b5a0e5c7b681491d7a17e43b287670ec61d5c0d987e7058202242a081fc812300cc36940458b4606140e88103072e061c2d685b3021607b401983831022031c19385470f9a011440384f11115011602280910d8d031e2fc835f0292042c0f6803307061d943b387630eae20040d987e715323fbc06384f10b1e150412f85768cef061c33b8c7d0f3e204c87d804503652ad627885411b6d01d659487850dce1dec39184f7043e01247ff8afd065a3d446008074954f087c89748078ce6201c7f74a79984205ac6734a6d8ce213745bf4a618c3a325a52ec4e1021616cc56346d38da62c5a522d0c511c9278666e8ce9191626c626d8bea92ff13742f38e490731255607480290dce1bbc03980091b7923361198eea87d30e141f448698092087c7db4859954e2782412c56f04c919ee35988248c4f19ec31348218a06206a382cc1f199633343828cd6903300d46084793811a137c2f783830a8e06740cb8029103e30243f888590d5a1dec0718791164615bc2cd87f30366041c02390fa8e130ac42d64665a282366c149418f8cca063a001c4e100051bc601691248d7b076c410469f86ca2d5202fc69f00bd07ee00b8cb8813b07ec04e419383262fd234cc699177d05360f0814c8d4b1a6c59d467f85ee1bc2311c501186d182e26f90831031178e5258a450d4a101c6e04509843e306464285e319191416717899286630cc44f544758d661ab455a43b380860c4217ac67f19ad0bce5258a5d147d070e1d688cd091105d625082f48253182c20a840300ca02dc01a902f00f605d45b086a505e604a434586051e1e070a094c035082a1a94179840316c205d4384807d00f602dc8178b2d0c1601942848475076613240e18d9321c60d5c2128cb90522112409441c3882a1a9428281c308f211a421e8c608a131054201803511a62d840ba86a50a0a0bcc38480b7165a182c7518ba902a621a45ea86891c260a4c4a88c7888ef03441044475a026) (ReplayFast.packedGroup 6 0xb41c18b7b0b660a8c42a85a3030a0e5c52e8091008a186c0ae81d10ced063659487850dce1dec3d0872305b600b4288838304ea25644ed8c91000a34640f486db00923ffc0868d970d1e40cc3638077018207640c649db9b9625641588afd1921248e2218d208c3f00d432b8c9109ee334410c861f065a33ca311c62300691b6e36d8b2891b334644698d2111b204344698c2719e600cc1c184e7046627a46a48d01189e367c025877b0f0a43ec37b8cad16a2093c67148d999e634640868c2708c233423ffc4e70ff7140426a472b88ae3c1238ec71d0e82098a311c229192208d468e823119a204ac311864b0886113458587fa8c4708c4668872b0c451fee68d8cf300661832395c12b046a08c439584430c951cae22182351a3a188c2208cf309b6184c69082a9085a34648008f430ff5188e3098235046219441148c91046a347427b8219065a1134679460d97963bdc3b543f9a0962362153c2a7054a31ca1f2c3f907c90e9601484d7074917562f986590baa1aac3e787fe8a731e4c603453398d60aa414d8d21013632fa292c4c70982135228ec1b10fa10ede1db84d487eb0fd449144d58a7206c429943f987f21cac311815301ad0f9627290271d2a14ca1eac06921f50eee324809286d306c430680938afe1afc1c881b10a4e14b41f2809306d2181c1dd845d07aa154c73a8d990a4a13521f2c3910a4e06c42bf81cf0a3a0c2c64085531d8a0f9228ec3910afe073c31a845d217a0f740d886bf2276154c46487d11c32182a1f2c3910afe18fc85e86bf11920f94163401b803608521b4c3910a5a149c0d8857f190214741c0824506d10bae58282ea92eb03644ba449783a6125a4e8c745102d27367d98b48935b3bb448448e193a206c474142118422001242ac5b3054626b23f2c30b1076095447047bd9e1e105a3d7c2db03de08a43d747199a6a187c698468599ca32ec5a58ce6810b1afc04246679de61c62298c1b10b4d065e10f81968a5300d461643c59a3a088461343c190aa054205cc0b91ecd0c0e3268ad30c0e2ed2164c1b1082a0b243f241b18362113c33341b18606199c02083d90a6206c479e85290f7a10d48108b75078a408423981c721b90c0e333844d036231b433387a7185608ac64a823319aa34bc15483df07a610d46298d111a460e1c04783c08363110433341ad8816078435a806f09020c0c7488f3517b61a140d881ad1e45268635280f301f223143a348a99ada42ca17ac2ff05e9125e24b88a88d9f125c3674075892e01d2022c497008919de24b86768f27125c3c940c7892e031a089c4970225240624b89008dfb125c37e497f892e37aa29ec4970a79222624b888892d3125c6c34673892e19ca406c4971019258e24b8f5e8e33125c38c471d892e1c720d9c49703651b6624b86d88e37125c38d4687892e1a1a40bc497102d1f3e24b87ce92c3115c38242c980b208da07fc4f70591034e07e80ff01a604a24afc4f5191d248e23483b0922b2d3c57447d989c22c5c6ea877d096a1f62470ce4d1b920c42454c5911e12216c2d9870d0f9a13cc480488b8a22001243fc41511a6010c29d43b3826a318a003c0070765020600380808fef001c3fb4869800e2a22425c00712d103c600380f088df001c237448d800e1232021c0070085028e00380a29083001c4b04823800e2f020eac00703a90fde00383f6839b001c0e647e7800e38f231dc0070c751d1e0038d9c8037001c00d451d800e14722f4c0070bd105f6003817c8a9b001c2a646f3800e2732353c00716391a960038bc88c1f001c4b1460b800e2db2304c007167d159600386a48abb001c307446b800e11aa28bc0070ac9132e00384ca8a13001c28b44b7800e12da1f2c00707c9136600388a8876f001c1db4121800e0482231c0071045073e00381ce80f3001c03c41bd800e06f20d1c00703450c4e70b87d100260c4a210c1d7166237844d7436f80961b2a18ec0070b160f9214acc2f02d231c210ec29f054231ca0e2c6930389080e0b5860a83f3194c29780928397001c1db836f046d04e618d8e1c815b0ac46e54005843200d410c81cb0fa2383400280ad18aa0954128803d1a622de46588f670a8e118c18e86711e960ba435340ad800a34c40568b790396001410c87d11c1a0e643c287810efe1bdc37787e90fc204e4353803f1cca118c53682a11cde330a09cc78d0342408a056c005192e072c10c87d11c1a34c41cc877f0fc21e14377877b0f22137c02481e917122e340168383049e32c46fe839d0a8e2c8c2b0880b21f60c6c32f825d03f21ab40828d870f9a16dc2d78295198500160e582190fa2383410f84db16521dec3c287810efe1e4437787e90fc202b43538e651932118c09c8c1904062de4127821d190a2b0c28480051bfa0e74591880b0b22039c6eb885a840719c46c184af0976146c2ef4139843202b43538e650396087c12a82511e9635bc5bc40ad839608643e88e0d16521dfc3f0821f0842118c0568c4104aa094464c8b79190a19c415585471cfe146c2ae40ad8842118c0e582190fa2383459487850dde1b9c3bd821f02722de464c80ad00de0614643821d021a080c1948d7d20163212056c21d005a003c00580ad025a31ea09ccb290f0a1bbc26d802d055606844258139001e3fca210c1cb04321f447068b290f0a))) (q (q (ReplayFast.packedGroup 6 0x336c03f8da116262e7c12e8c73051e0a2e66382b3053628c441b82df131e147c512425d85160b4212dc54709be0e0c01781e90732301c1ce8c090ef61e143bf87910dde1f845918fa70ac6097412d8a8d101a0adc27c889f14d519162c98ab08c1f231434f860e8c7b38cc66a4621882a3eaa24bc4790ba6188424b4287850e004c57f46239e223cd216fcb19149d0a9e15382de8c3f2ccc3da8e888c1b200c77e82628b8b18f44ea88e08b830ddc03c45bd8556317a10ec21d121d03c610e82a318c5017e02f80f08b770d545f941ad8a3606b2069c40301a50d962058364838b1a240e2446d805a2a9a1f4c1e907d10a9e153846c8b47139c40345918d761af2274c0cd09d1067620a819c8a671bcc26944c3800a130a091c7f702450136045804c83ab19240ea44c789b61ff2258c591120109ae0f28b3c81e309ac3f3403b807603c2252c1b7038e1d1a02dc05b1e25126e86889c6878b033478743bd97c2314a1cdc417120a00021cbc54f0aa6073a1c9c3bb0721080e5e789eb133e080c117432982e60c7602582d8860b121c5fc42c58f1e0e62109c8d30ca106f630388ca833b15fc2be8e5c830b17543e6404585460112048c5b300620e0c151810b0122367c2d18855030a1dec0ce86ab02ba040c33b83968333033485a409d837a027445380fa810f275404340f78d623ae442640cfa1c603360f280b70cc203dc1528dc71c42372406780cd060a06641bf883b0d12191418a831d000a084c1628d8c863b02dc33082a51c4237246e380cd060a066441d82db1dc22b120ccc2a51c4237246e380cd060a033c07b8403082a0d5c0cc84c71b52084c194419986f20d5c1528dc7019e372478b80f7080610540cc87e5063a05fc194431d86f20d5c2018415072642c489a855d063a19aa1c9c2a50fca0d5c3e884150b96001451684fd1c32005c0ea419983321e64194c0050b950c1620a830f1096026c7d487350b821bcc1bc9042854b2d5c01a40f781ee08c407e422f92ae29dc8a38a7484071c3c58a4199882a447c731887e824f049c673418d92923352097c1291209049e664862519d1041e4ef8c12814f4444252408789c61352000c001010e113469040018002234c0534001814e00046358cf30066049c0438d211a36347426d84eb1fc23344306812f1921029e0c681271a3600046358c2702d633cc1e280871a42029c65f85c5020e334470b80171ab23f440cc84a106ae22520ccc10709c61eaa083c63f1cc5029e6798127014e313c2888d1b000231ac613816b16f6042c68f84df1fba126c14f879319c6093c65640a7984e000463581271a3600f412a8a2d19c6334415280a7197e042c7e084df1a3d029e01e8a2d19a2000463580871a42095467182a5014e138c0938d1b02d617141288e471a3e0864115820309be2b2440d81d31f82066449481070df9021e2e9800118d6049c68d808700821f441178c27060a28b41138d1d032e3242182c1271a36000463585d3010e08bc613816b19a20aa44a0422f8002049c46990ab0ca2192a043c00118d6188c67984e1000231ac0938d1b0ba62dec613808702d642840c28d1d0ef61e1465f87910dce08bc64886f117ca3344516803d189e0c14323824f195a14e468f4305824e346c0008c6b02d6284c84381a1015234646718d7d06520c6c65687d31a3d08be0938d1b184e42843c087b10fd21e143af84e7000231ac0b58185197e13841158d491c2e2fec07e8013045e20b466883690562188415488d5128e0c14258848521ae284a000c44f072634840008c27024e346c67990a1010e1e1468e86e71d8a334437883bc872700046138d1f024e346c7328219072634747628ee519a232440b9804908a60b646794393873600041c980868003049c68d88d31a3a2d8466885331cca08641148c910b7633cc5b987d70e4616f4000820105620acc6ad8cbe8b7b049c68d8b6119a214cc73282291922234c68e85bb19e62dcc3ed87831c02347a2ddc4530a672d844698d1d1a42113c30f44978ca22b6a093c42d024d0f1610c822b0db5049e49185d3024e11040438d1d11b2111463543bda05632421cdc45319e506360438d1c824f049c3118c6a824f234c68e844b1a4211245b0861e810f021c63581271e9632fa093c08718d633cc6138127031a1144690418d83da31ac6798b290f021fa43c286ef0ef6136c016838316f616cc1508ce31a3e111468d8d8904aa093c6278cad180e300c1ce8547092e3e9a093cb290f021fa426d84511a4216cc2f2861d088a346a043c12b073604ac6798c2716521e1437386f70a2200b40438cd1078a05a444c85bb00ee3244680800b14863c142308d210b8a14cc21b84870cc9021e6798b290f0a1b9c28880870886346c0938d0112b232440028e54824f2ca43bd86c9024e3dec68c408782562ca43bd87a10d9214440168d21031a34042de804b1ef21f240938d191b2e16c404381eb10f232b41278646810f0f8c7fa8827010e0ef43cd8d0c824f14446e58127056232440028aca873731ac613868f073605ac4918d1a87371a3c6358cbf021607b46798c2716521dfc3f0877b09b60e0c1cd849b053e338c12a8c4f1a3e093c6568c03073a09e440585911b7615a44edc4f310191b6e7a88c908d1f31ac65f810b19e6309c59487810fd21e1437b877b0206) (ReplayFast.packedGroup 6 0x1134328800100f202dc09488eb032901e62768fe1007233543d3844d0ca20a2c6978d2b045a31b201cc65700f200e43d384ed1fc211343288f3d1e3a2524000886b19b2191466b40798f4e169a01cc0390f4e13b47f0844d0ca2010434e8f3d086a11c201cc7a709da3f8422686510082016401c869d1e7a198405b8469084a364a012c1950bc1008601284790142234c07a80350042212c3288f3d082601ec41b825700fa03cc07c841501020d5c12e807914e2027e3db82a9053a317a040c02508f2028446980f5006a008442586510c4203cc32b826d082621ac41e8f3d00f620dc12b8341080603845458d5d027e3114651808d1e020f646654025806a028442580250102027c07980210142234c5698651006a03e4243860e81030094052803511a603e4079849f114e02845698a270042231419f80810d4a0a2416683c702b2448c0f884bc814b009404fc09f006a3a8c1ac409f8042190a03dc061006a01ec5828da502b221444d04025813e1adc0328025150225b44da87211495009604f8919004a06542f086b7006a104c201806509561f2c3bb80a51d6e3ff40a186a5118a20e44d28af6814b25744a08371122d027e012802108060194580809f13e224bc5058a1102ee260a04fc413004a0084580840301f20dec1ab809d013e28241e286a90142234c20a836110d612244d28bcf162a27ac55c81d70f7e3a446da825d0c2a12c204fc41512de293417d8de6813b2f445564081804200d407a80f301f2231434f8ae6804b00d4050884a80430f6412780f301ea00d405083cf004a41540678231004211e4880883912f20bca010c03501ea08c411480cf01e602841e7802520aa092c0f88213004210e46be82a705a620dc0c64021804a00d4050807d004205041634025814a00d446981f1082601ec03e80f301f200940be80810d261a2434a8553065e3b3c04f833504520e8c5718ba0810303e4079803500fa01ec0128121014a104c040868b013a11ac5ba8da2813b03e401a80810d1603cc03e807b004a05f446981f10462195c12788ad11ee033c0c881cc810303e4079803500fa01ec012817d014a02040d1854f20922c3c127833a810300d403d84130aba0f1407c80f300fa0094040824906b208a441c823115ba0cca040c0a1082603e4079803500fa01ec0f880a5004a02740be8121014e0cdc0e18080814f1054266858b0cf2029c2e840a5806a02840f8841300f601f407980f9048a090c23b8025013a05f409084290cf202942e8869b014f070c30540a5878a028401a80f311a61a4c34a827310ea1f7c32689490bc102860508fa913aa0f642e9803501ea03cc032841508a210dc22180a5082637c432b823109d6026c127846f05a609b479e85e10a661aa46968cf718da314c64a825b195d029605089d50826105406786c51f5200d403e8403032a190c11c81e30cae13ac06a85328143110c0508035014e233c052824b114d029601a8b61014a3a8c07980f9093e0542053c0a5014e104c01a8ea311a6368c1068150814f029c28684370fa9029e01a8ea30142054c4698b6107b201ec03e824f048e20e426140a591a62d840508239006a3a8c03d807d0806195c05280a72036054c12381e2814b195c050824f0bd600d4751807b00fa03cc07c88cf04960924012874702a604841da88390d09028601a812302a6181445380a501421a940ac80351d4603d446982570bd60d645bb82311c21029601a807d01ea029421b8472841b0c3410680a6824717ac2f680351d4601ec03e80f501e603e4469863f061a127c30391111c22229c3218359118a064c82a86a50246448c2878bb68c8703d412b463f806a08c401a8ea301e603e44698e110c1e07561ac81cd90720cca0e2c82f061e1924321863f0d820dfc0db84e7145a071427e80171b5207340ea46439d8a20ba31fc2bb0fa109be392826e8c6f30ec6828d2d192a30ac6608cf700a213ec26f802d05661bea2f4c10b083514ae0d98743104907e6295862d0c6e04942e285e903f115b62b68ddd1d25168627384d48aaf193c2a4c6071b090fae17f85e086a7135c1f543258bf20bbc53341a58cba1ac40ed818906a6187c44d8d81064a0692213c6c90f0e15245a484271849152667f8f8b195114c65d88a2e87670d541d9451f89ca1fea28bc4091b890f0e0fb888a87772f4c5564397843e01da199c151199106760ce8508864b04cc6a98be685a34214616428f8c021742126c4030a6108fe734892b0a9208fa0cec28f033a21020e2ca2d002a06c472382d109ce1f4476282df0c9218fc35f852704ae0e5c12688c9078607142cf857d064a0dfc0da888320850c964a18bb30002243c2f142df83620c6416882df09ce06c488c88b30c850b7e46684ff0a4a28b400a81b11c8e291c27385a104ae0edc126833306320dfc192831485a306c42bf83bb05be168427390bf05a10f0e31a845c85bf224c1dd81b106310b46899831885172c4c7c8425d806e195c01a82310516033c1bd82bb06fa01fc6d081b5036e1a2c3448059124e2fbc69784891fb2372c19d825c851700d411881f111a6093c1458a2715a642d456f855707860e6a145c03504aa093c1ab81f10462195c01b8cdb193609740f280d3000203cc28b8c7305160b4478e82d71afa12241e6845485172104145425d9936)) (q (ReplayFast.packedGroup 6 0x33620c6c003007105f62c9912e82ef332c66b8c8919b2164c4d840d383ca034a0acc8e5081626da0abc17305b101c60388dfc80ab0f6401c4021882a020c0d88021082a020c0d88f531aae169c01b865700fe0b2424c805503e2095412883d1222a055c4d385e108463f6202ac415010606c47a98da1006e195c164847b00fe169c10c8b130b1a384c1ec80551b1623d46828cf7157e34aa0abc415010606c47a98da1004a1eba0a9c03d145905160d88312827f04942e2836903623da4189412f844e0a1a094c1dd03c2236a091c3610e3904862b5873a823f3c4c1cd411988222a5208bc0c1102e25fc3a282b5100503f6201839f07ca241207ccb3706b1038607086c90ef61f5c7008d091eee34c2070c0e11c021df436680f9192e3ddc64740f98ed23bbc68340e19a121da464c40d599f200040708cef01aa00d41148c8d00a208642d38cf909ea000430985230fae1b241d483e3025d035606a85a719f2000461180e112de05a4632809901fa31dc48440e18b2633ea06accf91996000467d85930b4e2d8461180d512de03844f2806f1359038667d8227191a0e9404c8c4881ab319467c800119f6164c2d3896f149a04d44db40d1828a051c36a405780ae445459b824f22b1015e41f839322320b7c46684e7049e2082022c03500871f44006403b861e00960d880219c122f5c00c81c91eb100760018000800f02dc07e8003816e000c003801d0c0a13fc1d78003000e007431a86330c5a181c30080d107b200840708025007e358401d83cf028204140908cce8077000c00e860701aa0542012c003000e0074319862d01a20b1a00ec0030d16001c00e869303e20eda00ecc9f000f000c34d869301aa00740218045000e04fc0128ea9032600fc0a08df30232045c58d84c112a2410a003c045003a000c34d86930d1603540108607000e38cc01d8005176a3aa407c403b808a035401080030c0e001c3288479003a38cc021869b08062f74215803b1d520d640aa403b80ae07cc26080030c0e010c34980d5023e44040a08119022e254401d9042823f007406a8e330042011400380430f6d015e02280d50042000c30380070ca211e400e8e3300861a6c349868b080607d46a48df3002638843538951000a231c02b4045803a000c34d86930d1603542df860909d6048c3038605099607d431e80130d4e001438f4043803a000c34d868b00861824275860713e9010e7a5801d00061a6c34580d507b200840708d4b004a181c0038e330a123aa4181838c804b007406880d507b2100c20a831908aa11e417a401d823e0084001812900860f6400e8025008a332a08fc02100061a4c34581290086072c1b381f10b920b3c2b2847717bd011601080030d261a2c0948043039607c434d80d5008a0d0441c811f067209447104045800604a40108043003a00940a98c6102ae09546a38d451866011469b415780061a4c06a80211c4225446644153800607bc0f8812900421a4c34580430396007401280d51e96050408c895103220f2a012c0d50042010c0128948803b0354001860702a2000c345869b0c0e0084094836703e2180423b86930086072c10b801d0e2e2e7c328847901aa1edc4b3412983e2000c34d86930d16035401084030b7e182409184770c0e180c2658237042e05440638b9f0045034605b80030b8e1a6c06a802102520344754827122560d6441c82450a16134c27581f1027e181c0038e33199104fe06a883906b2008443482ff199104a600180d5004210dc094813f10d2054c17f815908ce055c4464159827e054c06a8437004221a41f54153886e008406a813f10d204a471080030b8e1a4c3458237039607c42698153004b1844012415383ee100c6e59129040504fe21b812901aa00840018607000e10b432841298006105427f908d000604a43038dcb0c6a008471085c701aa234489481d48253000c27f85a0824718c439a41018992140c7e34003879e02dc1ec800300420384091810118c9048e20180d51286272474380f28203304461f8c7104be31a2001c3cf007e05040828451087211140fd8b9f1e9602dc06a83d90042038420983b1024234446788d151a1e345c6268aa1020226cc780861f000504860908d3518ae30bc6938cc51a12247c696808f005207b483641218242312c6078c531892310c628841d1cd61272090c08f1e0232f467e8cf719ea308c67781ed005230d207dc8d11c3103e61ac83ca81e72fdc51f40d5819e0d5c06681e5004202dc78b8e2109b203cc06a840301f2433c11b85ca81f3038401083d901aa03cc05b80f906ae0334787868b03ca03ec78b819908062fbc2e5824f03de22e40828ae1185604840918cef0caa341a091c029070a012c3748b9c824331247658c4a80c301847ca40f999f630bc698865518ad03d614f832681e70354002821903ca008406680cf078a1a2c12a8f171c42372413582d5104612fc264835705c607d206ac199082a14ec2738415019e447c26a85010a0609541e2868b00423c5c5f781e501f6173c06780cd06ae07bc14888b915c233541ec80210c6d03264ee80b0818f25cc48b895d019225b2053c21f0b850296217844705b9028608a84b881271e54388885a8103023477d8b2280fb14dc04984d480f700fc4d440798546031a01cc44109da3f8401c8cd50f4e) (ReplayFast.packedGroup 6 0x203a0c9c0071339064600388e8831f001c45f418d800e238a0bdc0071c7505de003885682cb001c45240df800e037a0afc00711ad052e0038904828f001c20b4143800e079a0a0c00711f504de00388f88233001c46f410f800e23fa070c0071219035600388ec816f001c46d4083800e23ba03fc007120d0166003890a80ab001c4794053800e239a01cc00711e100de2738534804300e405b8a93004200dc03f805300b2020c11a8055073603541e7840081ab16042c2897680ab015405b86571526008408f808301d60194452810f01aa0bec5568bc5141d03564b68bc5125d015605b8a9300420e6c1f1803700fe016432b8c89199a1da4364877b016e2a4c041823519ae2c4c7c8805518c22e946654039816e020c11a80391526008410c865701aa00044a98f2d11d20bec0bb40d5816e020c11a803700fe016401c80eb00022a4c01082191626368432b8613037a03542688151105e0e6c7c8825507c637e4070410f94962f144f840f7806604dc37f8781174a380469840ed879e0002069c3990ef600c426d838303d615846fa851301a503ae008800281cb15243cf40cf8b26000a066c383200d02762db87ce8077004464140258806007601d82db00221634012911506ae172c04e801d14a20bdc4b9401d803a0bdc419883512da15cc48b401d803a23e44ca8a4b10f221ec764409d94660bdc4ab403b804a00ec18580110b1a0074041809d222a441460f849b1e960d5c5228c61026a20cc41a89730ae6255a04ec0110106278c4838e4f12d900ee008801d0076278c48389b5155a074c041896d00de033437a87071d2e2a6c30889c902f6304423c803f03f6050201dc011007626e400e88e503c2291404e8916807700ec4b8894112e61774733896a807700ec008801d0106075c06789e7149e01bc09a8c11007e050408e80e50dea1c1c33f847904d103960008dc50231033e01d81d70022120404e806f1589027679d87c51ad6188a01dc01d1149009600e802507f223fc00889d900022574037803b1b8a027201dc02513562a046b587c516622a1a012c011003a0dac012803b05b60d144f1890712da26d403780cd1ad61dcc1b6834f149503366e2800108222a4201dc025003a241c01280110042278c4b682fd1c9d00961b58011094219f2008c1b10b4e100c008802506d6065433e89b500020094008836b0d6e065420a890703be0dd43b787f90eea1e743b88801155a22c44578a4b069e06bc05484111522030c557834f051a177471480f70d02196432d83530c4d009601280110362169c0ca8a81080628fc5438943007502762088a7a80772a147f884a2804b009401d83571db500ee012809d0076089c00881b10b4e100c58a8d57043216340da8377067a0cec1288dcb1e96026c1ec8d8b1a9627840658db10f0a1bdc0668c5518de34945a88d32819b163453e89b10966302464c40cb99f619c467e409d804a0c2401dc357222900960d887550af615f42d384031ea61b0c41f8011013a00941848ac1134a2cdc82c8489036e21ac04d8462804b00440d885a7080627ac58a8203179e2cc43df8761004a08e41988ebd045d00960d885a707b206c42d382190b1a0f3c0128d3119f230f468940258b1a13dc4d88cfb0dca329a008c03b21721afc0d885ab0022009416d830d049a19f4531896d0292032a008c1b10d7e16ac01d84150aa229ec54089ab082a163401d88ff03c200442ba80c1150e228c450869716623ca42b9808f0f7e1f043e280ab1bc6377c6b58ed91b8a152c3068a3f128617f2008d0b9142242e401d8a030d62105447781df0362169c20189f106a20dcc3ba87c714162cc44c14007816e001a001cab312de000c0c88a8280072a940018189136d000e0088003019a033c1a0818c819b033485a86208007000c008caab121207845598aa5136e00445418431127e187c0548d8101ee3a1c2a284dd080e36cc6ba83be80232acc48480eb136e00044828aa503122aac0f086af01ca28340088361018203b4744901d028623f43338831035613742d8810f08b636cc3d2841e828726dc0c98ab281db07843dd87150326069a072cec107fa39cc53983b904720d340c740119566242407589b7000203945558aa503120784506836100221b64386896f03322a92008caab136e2acc48481e101d6000420380a9015603945068011112e11e40a1896f029605247cf816502be2a745329135061610e4630401186c22a944db818915562acc35788b5116e1efc3e08de30f661b643fc8e89203a043c008814712dd00461b1801122a61e5c40483bf0ae2098a075caab121207845528ab30cba1abc45a88b70806105c76383e30f7e1f143e589b71bc61ecc6b587770312124c2b9901d166629cc4048a831d8228341b080c104c21c6c07580ed04c6012408780a9015615c46e941998b7629320c9c355149906460c881db0d620dac49f83730eea26dc3e38b31155506464db8191155606a4526419183b61ac41b5893f06e61dbc3fc8775136e2aac55287c7112e1c4c0ed835b03122eec0d2815f01ca06ca069c58f01a5063655589b710622aca0c2c5b50b721f3a001c003016e35da0becfa51f7d034e2ac8184816f02dc00e88d3054a063401a821902fa000c81782a5003a034c32b83c1032905f66658cd7188a00c432b8c8902fa)))) (q (q (ReplayFast.packedGroup 6 0x30bc01580670037006c3634043807633ec0058c71008604bc1138cc50096315c05c82551a6a03d4675404b804230bc01d8b0b19f631c472c87850dde012c0468cb3049e03240d08cea80af03d4048404b98e20084617802b015d010e01d8b0b0042144467d8c2f1932001405a4025821a042c012403b8016113469a81311a6200846178c71057a32640cb84411a5900966628dcb1a4d002e0068021185e336400582190442086c6988e2b1931002e0128d2d18e200846178cd902d200ac01d8cfb00861dec3c2877d0f421b9c3668fad00ee3424005804908c2326469a84eb0b8a34c42328f051a4e115c7b88d69198a12d40f38e24807700346388021185e05a4015803b1a62171469a875b085e0aa464c8d2700920c5a01dc51100420292012c021185e31c466c802b0096326489286e70f0a00ec822800d004230bc6388cd90056012c64c91250dce1e1401d86e30f62009468481690a22147c00180b70c2639dc242404b801a00946848cd900961d6c6388cfb004230bc0b4802b1a621894395885280970094684802108f231c46178cd902d2011469886251e0a25c430286510ca610ec3608d9b02a10116006875a804b00341d0802108f231c46178cd902d2015c698804519f600ec01288850f02086410d8cc50f62326428185a30c260bac70f8f411a4d011600680571a620084617804b070a0e846388cd902d200ac03e83cd07b63454419875b18ae3264047821b224a07ec36e8cc50d921c8c022407da006003402b8d31004230bc02583a108f231c466c816913261b74364807d1ef2370c2778c990456168c175892480fb00340108c2f009631c44c986e30dfe000402083a119b205a422c8d27087634d41548811020a40441e983fa80af31c40108c2f19b205a401586eb04423eb47cd8b0b0dba34d43648f7b0876349a022cc991a122ffc0568296808733ec63880331b3e34d42e28d31161636c201dc77919f500760068d31009633ec0168b9100ca007469a84e10d963edc6d881d90ef61b2439180250262336414a81610132315c07480e300061d6c2cb8c990fe607a46e182970bfe044a012ccfb005a007469a84e11b621e14373804b0d9605ac8938c711d8a336200ec04b005a04942e28cd91a5a05cc89386cb0dba1b9c25686c90f0a3de43bc845918e210fc693401b811e0f3c68a40198eca326462b888b07b2004627b80e301ce03a4014804903d22e445858cfb07062fb43f8912f0d961acc3bd872315fa07fc0a48f610fda1fcc3ab81b31ff204445a6400d801a004400c8025062900660068011003a006c41f83eb08ae1f4401a80190b4e104486782108037004400e80350035009610b801d8022006400683fe8037085c02140198022011400d8125001a004418a80190d8600ec6c7800d030200740b2840303462f3200dc011001a087a00cc011001a0c5418c8f1d07d5003600680250d7e006c18582db002206d42d280190af223745d54025801a006c0e283770d7e0c2c1ab819d1b1e004429685270c9201f409284e9030216343e88df31c2e04c46c58013002a005c06f840f02b62dc4464853f18122a5c551894080370034042801100ae0512006c6bf001a169400685a70806004400d801d13b2278c5c381bb08f22c8200dc00d0b4e100c0088213000900361168011030200342bc859f0fa2385c00a8bac801b006c106802511a604fc006402580220c4401290fe8037234c324801b0a3a003200dc51d0a4e12dc00886330c92117407c85cd01ca1afc6df84030286007400d40f9896e18cc22e86490d7e06042a6855307c2050c07c848a827f1afc0088369027e155a116c6bf1b1d06060088035030108a61eb8caa830306040a98662843f0c5410bc0250b4d06060c083dd0d7e16a4331857f02890606106800d030200441ff4213803a2f0a108c5a70806004400e82ed0e0906062d38403041a0034008801d05da06044b085e0841b00443e841419296050403789ce841313dc4af409b919e026a101c6911bf907ee0b585e883e700d460f41e78c260f9a0ebccfb165234c20eac61d21423ef4242418b8ade03041b081e11fee07546da8f9703ae1efc3e5806700da378c70588030a8e0234068818b0306357a068c6730db22bf40688728830703040c1402f82ba04d401786d88307061c0c1860c817f151c046802900ee106c36e86e10f221f34059827f0fa5020670287c10ff2377c3df87610f96102c357835d22a62cd40c389af0cbe248405486750b661b440d886d9017e02020f2cc31055630420f1c14d0951071e16d849680bb071c02e40f5806603d20efc125183d03c62e980f081ff087c07f41dd89ae2ad203ac02d00e901e626e8078809b11fc315402f805e01320d4c19d07ed017602e83f48347068c2f185dd0351076e1b082b7057214aa0ebc40b11522f8a0eac40b10ee42ca0e9c8ab021d07362c486a28397008411b41af835e31ba0e4c005152e0724695874d1929072600282bf065a13dc60b816b18b5010e7268042838728744c38c2106aa27ca0a2c8d3028906f64e189cf12f610844e541b580320e4410841b186c2030438d41af96b600020acc2670411001e003815881fb001c07e41ab800e254a094c007025106a600386de823f001c08f41a7800e3cb20d2c0070735068e00387ea8333001c3844195800e) (q (ReplayFast.packedGroup 6 0x3c6088c5f18ba300c0f685b31f8a3e047c1880b1bfa15a40738092801f0a8c60e8b5d0a723282004c06500d2015c0388979003633b40978275193600440058d3318e633f401984f709b631641cc81a114923bbc3bd877f138a163c39180b30012003c0448a550402098c39f8bf101ed01c6005807704ea093c1a0806519fa01a469984db18e6004465a854719fa00cc62c8071011a207c60489c50cbe2cd46b18e0e80ef093c65a81eb00ca33f40348d3309b631cc0198cc70016151c0088c5900e2023440f8c0904f22714356858f13b60332038ccfd073a316202bc06519fa01a469984db18e600cc00280710036331c12a829b021631640058cdb07321dec3c880571862093c0058c5907321dec1c18cb507aa3f12038c069000a34cc0328cfd025e25e466d8255044231640058c3107321ee43bd824f04b21e4484540698a22019467e8b9918e6139c4698c3100d2352462c800b073214e40388785196a34bc37b86ef049e05ac3c68cec80e3003403284e711a601a46a48c591862144467e8b9918e614e465a824f02fe25e2034c8d3186201946398219046608ac66d816911a630c464d8049001630c416c8cfc80cb31cc03287a7186200ac02087d1145a0864115801112f2336c64d8c59049e05a414d8049196a331c03483cd00022ee4038406989ca1e9c6188cb51936012462c802b05ae345c6e583871a52043437483d9177101960068d3307b20004030c0cf0015017e27b80490a0a148202bc12f0f72093c12c8b23196a014e5a080791941013e64a8a611935012e006853a808739cc00e403d801a051a008c00b07be0044128803d04aa02641ee83d70002010c216804b18c6329466e8ce105ca33940f583830066380404b84c7021a33a43bd823504560b2c363404b801a010c2218001009628b44bc81908097013c001c00d0005010e00680430096000c027c00d0002002c0d7859319f232c468984df00660e542a3881f0ef61dfc3c887e11aca2d641a58192809700340008a2d046a008c0a581bf031a4294205891a8087002c10c8c6319ba33840198c0b0fea28b411a822b0046251201dc1971915009600681aa803b00340d240118fa202e400e800b04a202640128c730ce20042012c0b9003a002c1288025196a33f426f80330ac238043bd877f0f221e1c3f083dd07ae000468b8f8b080a10245ac8052804b0034128801d001619c40128ca70a8e0f741eb8d83000233c43ee8253041d0096005801d0ce2094417485470a8a08a200ec255003a391c674401d801609541288ca50a8e02646318021184200ac00e8cdd098e0f74000401d801a14441ed87f50005006e487821d0b7a331a00cc00d02ee06f2008cc6518ba137c1ca8da71015002e0058021185d002e00c801d0016006427580111da6009466c40198076331400c8613001600fc00d8d311a6a1c6430e85b319b234b42198d27022a11240eb80110ef63b4c11389d302060c541588281050a0a8418d8ceb151e0de41bb85fb00bd00ee00c801b1a62002c0128cd9025e004422484531a5a187469a40118036001464c800b0132315c6988cfb1616004405a40258032006c698800b0c4a1c642258d2c8033002c00c8f4b1989006601d8d350032006c6988cfb1652009466c87810fd22c2c3c5403b803634c400c8cfb004a336471f8c9916521df436682211eee3424031800b0132315c0148bed09e213cc25985230ef6040c3c8803f172210fc69386550eca03a401d824f19d6010c662811b048e3f8a021c299149e0284417831f147e1aec29e403b801613ac04c8c57007e32cc046823d1c3a096418d8f9500c23f8c1f78106804b006467d800b0132315c014803f003634c40128d351cca013c10c8eef1931009600c801b1a6233ec594877d0d9a002c0fe8c99025e331401284451a5900962d9801b1a62006467d8b290efa1b340fe87810fd21e14377877b0f222c2c005809918ae00a42f285df054233ac1278cb31f8a02347c180e901ce0094037823f03a900965f6852309661ab439e823c8033002c04c8c57003634c40128cd9057a113464c8d35007634b400c80a6804b13b4005809918ae00a400d8d310442009421e844908a634b469a8173038e3e6c6758d09049e25d201dc4490015009616d801b00ca002c11b8df2803b114c005401b801600fc737800d003614440988cd90eb6326410d801d1a121ffc6628843056628a414e8d350b8a34b40b9894e8037113c005c00b003604c4698401b808600ec58580210a2233ec1c1800b18e230bc0158e590ef61c8c00d8cc5025e326400281e900923bbc57e8fff00223d4415880c118ae059c012825111121b1c04a8cb2803700ec0108cfb18e230bc00d8d351722015c07a8c5704aa33aa00dc03b1616008467d8c711cb21dec0218383001630bc015804b0432222c03480b9025e315c3b28cc503da042c00d404b8ba600ec585802119f631c472c87850dce1dec39180430706002c16d8c2f00562e440258c9903d20124777846d15fa3ffc0088993072e1acc15885f90182315c0ae8167004a18a412886c7100a32cc04a81b28097002c01d8b0b004233ec6388e590f0a1bbc3738043185e00ac09782270756331462b876503da042c0258fad00ee3424004910319d6093c22184370aed012e3bd8043007633ec1c18c710042) (ReplayFast.packedGroup 6 0x35ac3df87b304b2025c07b89c3021628d4061848f1279042e02d83b91d1228e207bce050f821fe46ef87bf0ec2078435c865f135e454c42d8921166a0d346a98e0f0156042c591827d0e721cdc38087e902761794036c06d0eb1007e52580031c0a1f043fc8ddf0f861d5c3df81e1021a03dc0898a4f0d82373c18781b9003e04542f880450c9904567608a4b03c2000c70287bf0f861d5c3e08ddf0ff204340898a4f05760d041878dcf03721b0400f830512820b0c0f6811514ae266451b888104f6045a08aca4b000638143e18757021a3b040f087bf0f82377c3fc8113149e0aec1a0894102920b0416187a908fa37a45348995022a0e240f68a4b000628cc08bce050f82377c0f080810266216a089c097149617e43ac882b0006025c3098ec11476096452586d7160604463b086b9135e197c59a915312c60d3449085db1c1e16cc09040f7812e03da086c09703ee03de789803d000101b62fc835f1c0a1f043fc87c310021d5c38387bf0d7212041778ff91e7e40541928fef0b66042c03685191ffe1ca439387010fd21d2409e85e7050612c48a940299d3a1efc6f187c70f9615bc2cc907f0d721eb45e28ec31c16200c0148bd906420c8c0d886cf01ee058430c83070eba2bf2084c56f178a3e5c77a8802820f090407e41058a2615ac7e141038466012a07ec01104ad03e61278ca281ef15bc060836103b6045a07ac56f1f3903c60028cd719123be462240ed92a21a841ac40e7871e09ba072c001006e33e2070cc11044231ba06ec447004d02fe11380ff18b50236557804793762aa4070800308161ae485b87bf0ec2230c4608047142200742c480dd1ce63a9c11c8a7706923a82023c40b0d7242dc3e287ef1ad61efc3b08de30f9606240f083610ade03040d888251c160d945e28ec31ec23e7402384f7011a02ac26b80d1017d037e102801c811314440fb81ca805f00040058057005e110467c402f805e002c26f8001002201ac05882270112037c60b9131181d037e016845f096629f2044cc2d18aa18bc64b406b8016137c000859305a2315408487030bdd00be00584df07060b6c000800503ee04bc0678e010f0a1bbc001859305a235545c4822503da1cb40088c5512aa2d4c2f7806b03a202240178445035d033e018802d0022303a003c0071369003600681d2800f003400340c9801a03f205cc00d023d02ce00681a6816300344f240ad801a14ca053c00d0f79029600688588143003488f409f801a296a04cc00d1c59025e0068190812b00345754093801a063a048c00d15b10216006888e80fb003429b4079801a24d203bc00d143d00e6006803880eb003450c4073801a2622038c00d10dd01a6006886c80cb00345104061804200ae6298c55181e00ac6208065032e1b9c62c878516521134624402b80c23144607843718a631540158c59077a3914621812f188a009c15482210fb23122030c061089a0af4013406198920e0c62a8c530256362c3b5877b0f021fa43be86cd00c231643d887850dce1b240348c4516e605b43128c411c3e120c3958c4a80d310646298c552272303c7bd8c4b00ca089c1704065800a3954620406198a616c430e87a30b3a36246218c45001613140978c4080af00340674053985a004462a80290016036c1ec810907a605f4689404d9a6619c467440378b26002a013c00d07b20004030844107be0084435865118aa0f640848058802f002c1a0800912f2006c26e8671055604bc61f802718b631bc01b802103ca005c0a783a5000201342b187e3079a1bb42aa404d8a8a0f34634403780120aac1a08979004e31bc00d812f18b613dc0f4800b187e0014583867109ba362c6328037070636c440f912f0bae186c30a81dd1c6a1dec3c28543102e2d8439186ef0e8a079400b8fff1c1602c200bc00b0012006c07881e5055604bc61f8c5b033e066c0138016806f2fb46324017802e31ba013c2330fa2009a00bc075074a31941ec8000802b014c62e400f8a22234c0078275002a25e412a824f0016362c004801706ba00dc154804998ca304461f803318b900de60f8c611996311465187930819005e70382a918ca30fc1ce8c5c802b003c2738a2d0466005c00a86d30d32003411984fd039e14ea00ac009004e0aac5168017002a003c097813102a608cc11c824f19ba322c1c18d9f0ef61e1436480370092240c61e853f19c201346fd876907c60f3c5d6404d89ce14044f49036809300242ec81310cda19bc0f482ab02a6311c4698c2116d2137428885590ad20fa43e68dfb09f227a44b48a7912a900de00680091b3e1dfc3f087810fd21dec39186c911a60aac6108b6909ba0ba425784b30976150c2a085df0c261acc24a8037052614041588dfb1c4e1da46e18ed90bee2742013c0090262137451680270026003c097815304ea234c6328c11187e316c1cc80490ef61e143c0877f0d921b9c37787e90fc200cc62e824f18c636b46c18671096612ec2a28c6900ae01cc05881d101da1654797800d11a6304411982db0a22184c02680371ef214046fd405798d230fc288800901d2038c1d387891bf6177c3b486b30ad900ce1cc877f0fc21e14377877b0f2213747e28f811f06202c0738f08801f234c288800900362a8c04f8255049e0e0c27081311b162e5c1cc877b0f0a1dfc3c886ef0fc2))) (q (q (ReplayFast.packedGroup 6 0x363a987510f8e1dc41b689ab150200345984083811a1774059407f8116048a03ec00304460214112406f80de01fa038c50300e101d603a882480f301040268052800f006400380f280ef1b04181407581820314057407381d20162038c4e300f900964ae802512d901a62ac8dec80cf04940208ec5001e0062032c34d018215bc1b086ad00ce01943a1876710261b3c1328d530475019638981b302ba216a014c069012602c44f180d5011a25f44308863166200a403289d680d3278c05880d5081605d2032cec106ae053400f405584321b041ab8ddb000a06dc0dc824f00aa09c42838583144e13ac7b38013013627e410a40558d8239341818763220900e66958c2b19ee089c3f880ff1929007e00f8a0300720d5c034806500aa01e44df82bb003e280a032c01f140e01e44df82bb00ca01a600f8a05130e01e44df803906ae0aec03489330032287440a8a1480d301dc50d401f941602a4041801f130500e601c808c80cb019405d4039930627f401c8a0b015600a201cc03900d201c403a8073012e15ca05dc0551445025e03c89bf081603aa03bc0550119019602a893901060154032840b0d6a078403c89bf09023cec3e180770612006443e89fa80ef120402a898d003204d417d809680ab01dc02a80b70232451c00c40a980f203ac4df40779306006403b8e050f82377c05489370b76285a054c40b228e1774733893080ef03bc03b4079843201e449789bf00de020a03cc0a9137e02ec05e83570032034406f82f700f202dc49c8911019224b206fc0a9006a00644df8c1f0616393400281df1c32023a068c035003226fc06882f901be14a428d806500e603be8a3807881bf307c00c804103be3b1400740d180ee01544c58a01144603262058028817b02ec01a80bd184200640648c11026a068403c80ef016d032600c8f4b08a2256a05ec0a9137e01cc08c89110d72102c0d6898b0d8220bc0e2837f05b600140db91651f92133c4c240bb817602a41ab80bc8187024409a8098817b00644df8075143a261c05e8a1b0a360be42ee8035185a077c61840bd93fe006405489bf006a24cc17b8135183e20641858f1913ee09dc60e40bb806a070a054ca0b0152000a055c40b010502a601e89bf01520bc400c40a9807a020c205867c814702f44e2409799aa1114630408f801e0106226844f011e093c0208a2d12f20062047c435089e11043d38041145a0b1c1ef808f19aa307c630816b148202da047c44f08820f7c2728045008228b41e982d7058e1e9c047851f0a4a057c2378f3d1579023e227844107a60b1c0208a2d16ce0324000408989fe129408040858a3605ea003c003011a001c35d8e4102f225b2040c17b13cd016e6788c23189233bc2a2808f1399011e1cc87f1181d00f64ae810f001a2a040f0808509521f046ef804714fe26ac2dd8018800f001c6a740298e1e0062012c0251d0d006609b8003149600f451f801f003200f451f8a4b03c2000c35c809713022c948548029112100f6046803d1496078400186b9012e002c2ac808106c215bc060805b166203d43d68bc50f7e1f2c76180ab0152378c42f885d0306200c068891c80b7000c040856f007a292c35c809712f6016c3a187f310060f0c2cd40818032260401e809714962cc43e28d6b003226f400180970002002c52581e1006a24a403780ef1b8a0f3c1ec8c25058a308a01ec0191496000c35c8097007a293c15d834106ae02044328867125226044f78187022e04b44434081807a293c1878a4b00061ae404b805b00db15bc3a187f3100602242cd405b812e292c3e38b31132900f600180971496016c79d87bf1bc600f42408109003227c202dc03d0032000c04b8a4b1252244c2b78e051f861efc6f1805b0c2e042201ec00314960c2401e893b0bf2016c3df8e0480b7000c00c89290ade20a44158a4b03c21ae404b8963127a0d5c0f1403d8006025c5258f3b0f8a1fbc3df8de309020b6c35c805b007a0d842b787ad1c163d842ea8001020a07ac2a3855b019a0f3c1ec818b070e33c202dc0190006025c525806d13d900f600c8003012e292c42388450316260200fd0d7008d00665258003003228fc59c83411c0a1f2c3bb805b020e28fc00183470b220d0a00cc01f012e00643608607220a000401e80430b12028a00ccec100b602ec48e89cf1386217442f8a4b000638143e08ddf03c200644bd80ab10b60d3409680808177293c7608a4b000638143e287ef0f821fe46ef87bf04b2078404b81ad0cf61a0c4a5882b127a0444489405b81be007e00f8a311496000c702801f10e61f2c3bb87c10ff2377c3df825903c21ae404b893b00b6293c1808a3f1d82289432f85db131e04444d79153124217d42f9873a80b7007c4c78a4b0006381400f805b10e621c43e08ddf03c2435c51f8ec1057628941a0885b025a045a02dc7cb0eee1f146b58a4b03c2000c04b89c1127601bc24785911b8a02ec51f8a2b1d821624512827122aa263a00fca4b0006025c00f8a3f167219f4173834101fa09041a1401f803e030c52580031c0a1f146b581e100b6294c0a0851680b7000c7608a3d149638143df87b300b60ee474f8a588187007c7608a4b000638143df87b30f8a0784061899101ee265c02d83b91d3e266a07bcd6b0332145a061c01f1d82292c0018e050f8a) (ReplayFast.packedGroup 6 0x1d2c01c85dd0bb200c445d820907d900e63a58d0b19fa32d464d82af1a5213ec02381eb0e9e0614711402f9f3a2ab200ec451002500360098445007e00340318f05219e143400881f11da6093c059891515d21a3408d807b168a3c1c06b83c920a9003600380190ffe072c16d80070ffe004401083410026111401f812b043210e4227800300d6100c02e85c1011a246400e800d055d00ae67b8d2f185634ac64a85dd1ba1008e3468f0501260eb2009c023089a004a011c2190042006401581f1002600bc0118227011a001c01c83e70ace303201cc35507662512011c021000e021c011800712e2049c0468355122d00ae00c80070026021c1a081ef03e200440108219000601ac01c822700560c241ab89a302ca2c4401d8a6f0e1500ae01c8227000e004c04383410016008401780531616004410c800300d607bc0f88075005600ee00380870682002c010805307ce093c05d89d51f52025430480ad07e20fcc1f1842700b61dec44e40398032001c00980870682002c010802f00a62c2c0f883e7049e086411b8915004602d44b88039053618946604039983e333418e8cca805f110c009402d83de07c46be820b1b95004e016801300320044010801712f230541198227176200ec517402d8032001c004802d06ae020c04685dd077500b601080190026005411382330012002c26e824f0022001c01683d90002030402b804f00c201cc616402d804200640098015044e08cc004800b09ba093c1a080110432362c02980750072187402f8bed005a02cc1044015800e023c011886b12e1004e01080130b5a00bc00880190026089c00a801f8b5a00840048017088228bc2ee808c802b004c16d8019002a0d5c0048403003900562208014803b001c0468b470bba37ba00ac013044e02e400985ad0682006400580530022362c004822704320d64184837906ee023405585dd017d004e00c808f01ba00440108219002601ac001401388f2100c00c80110042001c004800b002e25e40248053049e31840328c4516c6332c6518357001f034c1dd4007800e003c732800f0006001c0098511024a01c42e2802100460054064801e802b00640078013024a01040038f9900de332a009c055001e13ac0038029000a00640fa8013002a01dc01e8965003a02a40e68043012e022c31d407780aa006400a82db0006003c0468007001615642ad87d1005200140fb801100421ab42e9835b06a2014c7c6858f0a2a1dc43b68751055e0ab401581ed00ee033454b8cdd106a02dc1278a9f0e76329a03bc65901390056003800f09d607d400987d1005200140108015091a1b040374055801e111c31c86410042001c0148015003201bc02a837c80df000c046800700161564008803d1f320d446228cc9018a03e2033c0e118c1005667c88491845003e00a800f000e38640148005088a129c6ca86c1173e1a9a00ac00f000e3864014800503ee111432882db000600f435d8195011a1dc43ba872f0f8e089411180370cfa01bc05e400f800e00a400380190fa2002c00780670022005c0298d8b05b600240018613000a14540978aa3172e006c1c18399004a093c3bd85d91b760052007c019000e002c309808f12f2009c0108011049e01246c58669199603c4032807700f1001e0038451001d001e00e800f088a001c762838116ce00647098f4b023a0554147824f227e03ea012c81f09763cba007c00700320104007802500ce0084011822b0a5e144400181f90bd6032404d40258b8a023a003c085089e029c1878019000e0214008844d0042000c00b802507b2000457d8037057d029e042844d004d0216042830f0032029c00384511b2a089c0f7861300422e7c57c8f4b01da28ba035c06b01c9029e0428227061e0b6c00c80070c2602340058021000607244ae835100a600dc0634085810a001c2288650810b001c0088019039602140058003011a156c0108219004602dc05a802b014e03a416840a78006001c04680210396008c05b86ad0ca207c42f580a700da1f1c05ec96d02523b1a053c0bd00850216046865100423c1430286530d82114401180850049001e22084430022111400c800b0042036c02480a7061e01d4222830f002e11e400340a78006008400c800b088a004400b8053006e000402481f112f22b4c5138065049e1b0456f913f014d032605b80f512d903161cc877b0f2204e41ac4079879e002c6658ca30e66333a02fcc2300be323201dc00b002e002460a807918c600ec61040c18002002c62e81af1822080c61f40bf95463bbc65b404980220b6c013800912f2362c154829d049e012205acc1118ca0dbc6334053802200845c48ce9049e014a03ac021182231bc61f8c65017e0e62032c011004e25e41278a5f1c0d00b630e8361103a0e54196866d0cde1e143bf84b309e613c427b86870dde1f842af8c1718821d040168074806333e462a8c2d192e32c41c18031016a0e2c2a38561180e0e740ec881f0cbe061c032405399f231546378c2d0a7232c2027c5dd077a013c029861d074a30aa03bc25900ed007e073801e8087010c00f40bd82b2007a05cc0b9003d02b612c80ac8177070400f40b381b2007a058c207003d02be4a6801e815709640d440a984b2393204dc81b003d025e122801e8127090c00f408b8482007a042c35112b9)) (q (ReplayFast.packedGroup 5 0x643e8800b00520014029832b053e335c0978cc28007003c16d80070002012c006800503ee006400584d70fa20024732801100420244001807d006e146c398805901021be46078c111846123c09a80a2801f001c000804b001a00640048e650042030c0334009800e000402580090016003c026808c801f000400c87d1001e0024001800700960034002851b025e00540098cdd054232f2009c003001a146c00a8019000e000402588bd1176145401a800b01b6033c0094015800200d400380811861003e00a8445000e00040074015803200240038001009625e400d802100221f4409780170a62007c60a40098006001c000804b00420044127800b01b6002409580190fa2005467c8d3318aa30b46588383019e011c01981eb0a8e1dec2d98f270ad200ba00ac001000e000c01b801500320c6401483570a360eea00ac00100121114003800f809621ac0008007065602040f9400980160d0400180070002012c00c87d10012014c01b800f01321154046809f083202943368490801f000412780070096003c00680050b0e05ba007c00b049e004401083410006001c000804b004e014c01b801900120054024847916c631846228e071946332c18d800e80272e9c01280690ef500360148001800e003400c80010206021c0aa800703e2000426a81030142003407e8013007e02241058d608003004c228800d003203f411c80110042004c222821900060234005804d01b6163c2278001003a089c015853101960d543388d0b1862316464d805107162b5481f817102c6038c03f89c4803b004c0068019011a000c005804d006e001c23a80fd088a00fc0e5886b02aa046c01880b08003000c00c800d0016023402680370002004c22780db002200842228219079e0074113802b0a62032c1aa867118b2213c68b401d801a006407e81f10026072c0aa802d088a00fc34680970045003600e8045049e004c0f88ed30022008400684450432001c005800308ea00e4229843f0e6a01ac2d784030076010401e804280833334382845919a500f610c803d19f230b41948d06807b1894018403b99ee34ac6298caf1a0a13d45e340398026111400e80450042000c0038475049e07c476980110432009c435806b0806010c018c00700b2000c03687c71c0a2ab200ec01d0032002c12781f1004200340098445007e086400380af006214440208103000602342b78039005f17740038059005e000a01ccd0b19fa34bc66d8c9b186201440ab403180260034003800308ea023422780190016004c010803f03e2093c0578011068210e400980030ab215bc0e582db01b60d840958219000e) (ReplayFast.packedGroup 0 0x480011cca001c025800318de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25698 : (runProg 6 (evenMask 217) (s25698,get4 s25698 0) p25698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z5452,Z941,Z941⟩,⟨Z2029,(R Z6668 u118 118),Z2029,Z2029⟩,(R u127 Z3045 127)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4399 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1259,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1259,Z1259⟩,⟨Z2261,Z7127,Z2261,Z2261⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z404 u88 88),(R Z4855 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1413,Z6100,Z1413,Z1413⟩,⟨(R u113 Z2623 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3418⟩,⟨⟨Z618,(R (R Z5088 u78 78) u90 90),Z618,Z618⟩,⟨(R Z1657 u88 88),(R (R Z6378 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z2846 127),Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z5507 u126 126),Z990,Z990⟩,⟨(R Z2108 u42 42),(R (R Z6795 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3087⟩,⟨⟨(R u65 Z238 65),(R (R Z4513 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,(R (R (R Z5778 u36 36) u100 100) u126 126),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7398 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z447 65),(R Z4926 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1455,Z6168,Z1455,Z1455⟩,⟨(R Z2671 u36 36),(R (R Z7551 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3467⟩,⟨⟨Z688,(R (R (R Z5114 u78 78) u90 90) u126 126),Z688,Z688⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,Z2902,Z3697⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4116 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 Z1051 86),(R Z5540 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z6918 u24 24) u88 88),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3113⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4585 u36 36) u100 100) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,Z5918,Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1500,(R (R Z6293 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2701 49),Z7637,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3540⟩,⟨⟨(R u79 Z748 79),(R Z5222 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),Z6492,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2943 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4213 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1150 u24 24),(R (R Z5611 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2212,(R (R Z7083 u24 24) u88 88),Z2212,Z2212⟩,(R u63 Z3136 63)⟩,⟨⟨Z353,(R (R Z4754 u78 78) u90 90),Z353,Z353⟩,⟨Z1397,Z6008,Z1397,Z1397⟩,⟨(R u49 Z2549 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3353⟩,⟨⟨Z573,(R Z5009 u76 76),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6352 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2777 u22 22) u38 38),Z3589⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5272 u36 36) u100 100) u109 109),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6568,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z2987,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R (R Z5465 u36 36) u100 100),Z950,Z950⟩,⟨Z2040,(R Z6702 u118 118),Z2040,Z2040⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z195 1),Z4424,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1274,(R Z5747 u112 112),Z1274,Z1274⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7308 u24 24) u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z4865 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1425,(R (R Z6114 u24 24) u88 88),Z1425,Z1425⟩,⟨(R u113 Z2634 113),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3437⟩,⟨⟨(R u15 Z622 15),(R Z5099 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6389 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2852 127),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4065 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z999 82),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2125,(R (R Z6800 u24 24) u88 88),Z2125,Z2125⟩,Z3094⟩,⟨⟨Z249,(R (R Z4565 u36 36) u100 100),Z249,Z249⟩,⟨Z1304,(R (R (R (R Z5782 u36 36) u100 100) u109 109) u126 126),Z1304,Z1304⟩,⟨(R Z2478 u46 46),(R (R Z7402 u24 24) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3264⟩,⟨⟨Z455,(R (R Z4952 u76 76) u90 90),Z455,Z455⟩,⟨Z1478,Z6244,Z1478,Z1478⟩,⟨Z2680,(R (R Z7556 u24 24) u88 88),Z2680,Z2680⟩,Z3505⟩,⟨⟨(R Z697 u46 46),(R (R Z5137 u78 78) u126 126),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1788 u36 36),Z6432,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2909 u88 88) u118 118),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4136 u78 78) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z5546 u36 36) u90 90) u100 100) u109 109),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2177 106),(R (R Z6949 u24 24) u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3117⟩,⟨⟨(R u15 Z318 15),(R Z4648 u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1375,Z5960,Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3318⟩,⟨⟨(R u15 Z518 15),(R (R Z4977 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,Z6306,Z1506,Z1506⟩,⟨(R u49 Z2718 49),Z7713,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3559⟩,⟨⟨(R u79 Z752 79),(R (R Z5230 u90 90) u109 109),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,Z6516,Z1913,Z1913⟩,(R u113 Z2953 113),Z3763⟩⟩,⟨⟨⟨Z147,Z4324,Z147,Z147⟩,⟨Z1168,(R (R (R Z5616 u36 36) u100 100) u126 126),Z1168,Z1168⟩,⟨Z2223,(R (R Z7087 u24 24) u88 88),Z2223,Z2223⟩,(R u127 Z3165 127)⟩,⟨⟨Z366,(R (R Z4767 u78 78) u126 126),Z366,Z366⟩,⟨Z1401,Z6032,Z1401,Z1401⟩,⟨(R u113 Z2575 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3372⟩,⟨⟨Z579,(R (R (R Z5015 u36 36) u76 76) u100 100),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6357 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2808 63),Z3596⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1984,Z6584,Z1984,Z1984⟩,(R Z2991 u42 42),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u81 81),(R (R (R Z5472 u36 36) u100 100) u126 126),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z2059 102),(R (R Z6734 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z206 1),(R Z4456 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5764 u36 36) u100 100) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2318 u46 46),(R (R Z7313 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z4906 u76 76) u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6128,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2647,(R (R Z7541 u24 24) u88 88),Z2647,Z2647⟩,Z3455⟩,⟨⟨(R u79 Z656 79),(R (R Z5103 u78 78) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6393 u24 24) u88 88) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2870,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4076 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1010 82),(R (R Z5520 u90 90) u126 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u106 Z2165 106),(R (R Z6805 u24 24) u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3101⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4575 u36 36) u100 100) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,(R (R Z5786 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z465,(R (R Z4961 u76 76) u109 109),Z465,Z465⟩,⟨Z1490,Z6260,Z1490,Z1490⟩,⟨Z2691,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2691,Z2691⟩,Z3514⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),Z6452,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u49 Z2920 49),Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4160 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z6953 u24 24) u88 88),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3121⟩,⟨⟨(R u79 Z334 79),(R Z4728 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,(R (R Z5975 u24 24) u88 88),Z1388,Z1388⟩,⟨(R u113 Z2537 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3323⟩,⟨⟨(R u79 Z550 79),(R (R Z4987 u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,Z6324,Z1513,Z1513⟩,⟨(R u113 Z2743 113),(R Z7852 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3566⟩,⟨⟨(R u15 Z759 15),Z5236,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1954 102),Z6540,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2961,Z3769⟩⟩,⟨⟨⟨Z162,(R Z4369 u90 90),Z162,Z162⟩,⟨(R Z1179 u88 88),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,(R (R (R Z7093 u24 24) u88 88) u118 118),Z2237,Z2237⟩,Z3195⟩,⟨⟨Z383,Z4810,Z383,Z383⟩,⟨Z1405,(R (R Z6048 u24 24) u88 88),Z1405,Z1405⟩,⟨(R u49 Z2595 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3392⟩,⟨⟨Z583,(R (R (R Z5019 u36 36) u76 76) u100 100),Z583,Z583⟩,⟨Z1629,(R (R Z6364 u24 24) u88 88),Z1629,Z1629⟩,(R u63 Z2821 63),Z3616⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2006,(R Z6622 u118 118),Z2006,Z2006⟩,Z3018,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5503 u112 112),Z970,Z970⟩,⟨Z2083,Z6774,Z2083,Z2083⟩,Z3080⟩,⟨⟨(R u65 Z221 65),Z4484,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R (R (R Z5774 u36 36) u100 100) u109 109),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6144,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2658,(R (R Z7546 u24 24) u88 88),Z2658,Z2658⟩,Z3462⟩,⟨⟨Z677,(R (R Z5109 u78 78) u90 90),Z677,Z677⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6397 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2883 u24 24),Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4092 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5527 u90 90) u109 109),Z1023,Z1023⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6846 u118 118),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3109⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4580 u36 36) u100 100),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1351,(R Z5872 u126 126),Z1351,Z1351⟩,⟨(R u49 Z2517 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z482 u42 42),(R (R Z4965 u76 76) u126 126),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1495,Z6276,Z1495,Z1495⟩,⟨(R Z2697 u100 100),Z7577,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3524⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6474,Z1871,Z1871⟩,(R u49 Z2929 49),Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4184 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R (R Z5580 u90 90) u109 109) u126 126),Z1129,Z1129⟩,⟨Z2191,(R (R Z6958 u24 24) u88 88),Z2191,Z2191⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z343 79),(R Z4740 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,Z5988,Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3327⟩,⟨⟨(R u79 Z557 79),(R (R Z4998 u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z6342 u118 118),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,Z2755,Z3578⟩,⟨⟨(R u15 Z763 15),(R (R Z5258 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6558,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z2972,Z3794⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4381 u36 36) u90 90) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1242,(R Z5700 u109 109),Z1242,Z1242⟩,⟨Z2242,Z7107,Z2242,Z2242⟩,(R Z3203 u46 46)⟩,⟨⟨Z397,(R (R (R Z4816 u36 36) u90 90) u100 100),Z397,Z397⟩,⟨Z1409,Z6076,Z1409,Z1409⟩,⟨(R u49 Z2609 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3397⟩,⟨⟨Z588,(R (R Z5055 u76 76) u126 126),Z588,Z588⟩,⟨Z1645,(R (R Z6372 u24 24) u88 88),Z1645,Z1645⟩,(R u127 Z2834 127),Z3620⟩,⟨⟨Z924,Z5441,Z924,Z924⟩,⟨Z2024,(R Z6646 u118 118),Z2024,Z2024⟩,(R u63 Z3025 63),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R Z5454 u36 36) u100 100),Z943,Z943⟩,⟨Z2030,Z6672,Z2030,Z2030⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4408 u90 90) u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1260,(R (R Z5714 u36 36) u100 100),Z1260,Z1260⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7165 u118 118),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z405 u88 88),(R Z4858 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1414,Z6108,Z1414,Z1414⟩,⟨(R u113 Z2624 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3420⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6380 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2847 127),Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5508 u126 126),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z6796 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3088⟩,⟨⟨(R u65 Z239 65),(R (R Z4515 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),Z1298,Z1298⟩,⟨(R Z2475 u46 46),(R (R Z7399 u24 24) u88 88),(R Z2475 u46 46),(R Z2475 u46 46)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1456,Z6236,Z1456,Z1456⟩,⟨(R Z2672 u36 36),(R (R Z7552 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3498⟩,⟨⟨(R Z693 u46 46),(R (R (R Z5117 u36 36) u78 78) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1782,Z6412,Z1782,Z1782⟩,(R Z2906 u118 118),Z3703⟩⟩,⟨⟨⟨Z88,(R (R Z4120 u76 76) u126 126),Z88,Z88⟩,⟨(R u86 Z1052 86),(R (R Z5541 u90 90) u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z6946 u24 24) u88 88),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3114⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4587 u36 36) u100 100) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1367,Z5930,Z1367,Z1367⟩,⟨(R u113 Z2527 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,(R (R Z4973 u76 76) u90 90),Z512,Z512⟩,⟨Z1501,(R (R Z6294 u24 24) u88 88),Z1501,Z1501⟩,⟨(R u49 Z2705 49),Z7638,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3542⟩,⟨⟨(R u79 Z749 79),(R Z5223 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),Z6496,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2946 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4215 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5613 u36 36) u100 100) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2214,(R (R Z7084 u24 24) u88 88),Z2214,Z2214⟩,(R u63 Z3137 63)⟩,⟨⟨Z354,(R Z4757 u78 78),Z354,Z354⟩,⟨Z1398,Z6012,Z1398,Z1398⟩,⟨(R u113 Z2569 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3355⟩,⟨⟨Z574,(R Z5010 u76 76),Z574,Z574⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6353 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2778 u22 22) u38 38),Z3591⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,(R Z2988 u42 42),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z951,(R (R (R Z5469 u36 36) u100 100) u112 112),Z951,Z951⟩,⟨Z2050,(R Z6710 u118 118),Z2050,Z2050⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z199 1),(R (R Z4432 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1277,(R Z5748 u112 112),Z1277,Z1277⟩,⟨Z2313,(R (R Z7309 u24 24) u88 88),Z2313,Z2313⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4866 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R (R Z6116 u24 24) u88 88),Z1427,Z1427⟩,⟨(R u113 Z2635 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3439⟩,⟨⟨(R u15 Z630 15),(R Z5100 u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6390 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2855,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4067 u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1000 82),(R Z5513 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2135 u109 109),(R (R Z6801 u24 24) u88 88),(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3096⟩,⟨⟨Z258,(R (R Z4568 u36 36) u100 100),Z258,Z258⟩,⟨Z1307,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1307,Z1307⟩,⟨Z2479,(R (R Z7403 u24 24) u88 88),Z2479,Z2479⟩,(R u63 Z3265 63)⟩,⟨⟨Z459,(R Z4953 u76 76),Z459,Z459⟩,⟨Z1479,Z6248,Z1479,Z1479⟩,⟨Z2682,(R (R Z7558 u24 24) u88 88),Z2682,Z2682⟩,Z3506⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5138 u36 36) u78 78) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z6444 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2910 u88 88),Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4140 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2178 106),(R (R Z6950 u24 24) u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3118⟩,⟨⟨(R u15 Z320 15),(R Z4704 u109 109),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,Z5968,Z1376,Z1376⟩,⟨(R u113 Z2532 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3319⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,Z6308,Z1507,Z1507⟩,⟨(R u49 Z2719 49),(R Z7766 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R u79 Z753 79),(R (R Z5231 u90 90) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1923 u109 109),Z6522,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u113 Z2955 113),Z3764⟩⟩,⟨⟨⟨Z149,(R (R Z4332 u36 36) u100 100),Z149,Z149⟩,⟨Z1174,(R Z5648 u112 112),Z1174,Z1174⟩,⟨Z2224,(R (R Z7088 u24 24) u88 88),Z2224,Z2224⟩,(R (R Z3175 u109 109) u126 126)⟩,⟨⟨(R Z377 u24 24),(R Z4770 u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1402,Z6040,Z1402,Z1402⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3375⟩,⟨⟨Z580,(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109),Z580,Z580⟩,⟨Z1606,(R (R Z6358 u24 24) u88 88),Z1606,Z1606⟩,(R u63 Z2811 63),Z3613⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5309 u112 112) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z6594 u118 118),Z2001,Z2001⟩,(R u106 Z2994 106),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u81 81),Z5486,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z2060 102),Z6736,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3071⟩,⟨⟨(R u1 Z207 1),Z4464,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5765 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2319 u46 46),(R (R Z7314 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4907 u76 76) u78 78) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6132,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2652,(R (R Z7543 u24 24) u88 88),Z2652,Z2652⟩,Z3456⟩,⟨⟨(R u79 Z658 79),(R (R Z5104 u78 78) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R (R (R Z6394 u24 24) u88 88) u118 118),Z1712,Z1712⟩,Z2871,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1011 82),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u106 Z2166 106),Z6818,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3105⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4576 u36 36) u100 100) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1343,(R (R (R Z5787 u36 36) u100 100) u126 126),Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z470,(R (R Z4962 u76 76) u112 112),Z470,Z470⟩,⟨Z1491,Z6264,Z1491,Z1491⟩,⟨(R Z2694 u100 100),(R (R Z7565 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),Z6456,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u49 Z2921 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4168 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),(R (R Z5565 u90 90) u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2182 106),(R (R Z6954 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3122⟩,⟨⟨(R u79 Z335 79),(R (R Z4733 u76 76) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R (R Z5976 u24 24) u88 88),Z1389,Z1389⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7506 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),(R Z4989 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,Z6326,Z1516,Z1516⟩,(R u113 Z2744 113),Z3569⟩,⟨⟨(R u15 Z760 15),(R (R Z5237 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6544,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z2965,Z3773⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4371 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1180 u88 88),(R (R Z5669 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,(R (R Z7094 u24 24) u88 88),Z2238,Z2238⟩,(R Z3198 u46 46)⟩,⟨⟨Z386,Z4811,Z386,Z386⟩,⟨Z1406,Z6054,Z1406,Z1406⟩,⟨(R u49 Z2596 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3393⟩,⟨⟨Z585,(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),Z585,Z585⟩,⟨(R Z1630 u24 24),(R (R Z6366 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z2824 63),Z3617⟩,⟨⟨(R u86 (R u82 Z909 82) 86),(R (R Z5427 u90 90) u112 112),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2009,Z6628,Z2009,Z2009⟩,(R u63 Z3019 63),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R Z5504 u112 112),Z978,Z978⟩,⟨Z2096,(R (R Z6779 u24 24) u88 88),Z2096,Z2096⟩,Z3082⟩,⟨⟨(R u65 Z225 65),(R Z4496 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7319 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4918 u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨Z2665,(R (R Z7547 u24 24) u88 88),Z2665,Z2665⟩,Z3463⟩,⟨⟨Z679,(R (R (R Z5110 u78 78) u90 90) u109 109),Z679,Z679⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6398 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z2884 u24 24),Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4100 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5528 u90 90) u112 112),Z1038,Z1038⟩,⟨(R u106 Z2170 106),Z6875,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3110⟩,⟨⟨Z300,(R (R Z4581 u36 36) u100 100),Z300,Z300⟩,⟨Z1356,Z5874,Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z483 u42 42),(R (R Z4966 u76 76) u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1496,Z6284,Z1496,Z1496⟩,⟨(R Z2698 u100 100),Z7587,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3525⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,Z6476,Z1885,Z1885⟩,(R u49 Z2930 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4188 u78 78) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z5598 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2193,(R (R Z7054 u24 24) u88 88),Z2193,Z2193⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z5992,Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3328⟩,⟨⟨(R Z562 u76 76),(R (R Z5001 u76 76) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6348,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2764,Z3579⟩,⟨⟨(R u15 Z764 15),Z5266,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1963 102),(R Z6562 u118 118),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2976,Z3799⟩⟩,⟨⟨⟨Z173,(R (R (R Z4383 u36 36) u90 90) u100 100),Z173,Z173⟩,⟨Z1247,(R (R Z5709 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2248,Z7108,Z2248,Z2248⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z400 u88 88),(R (R Z4825 u90 90) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1410,Z6084,Z1410,Z1410⟩,⟨(R u49 Z2610 49),(R (R (R Z7529 u24 24) u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3412⟩,⟨⟨Z589,(R (R Z5059 u78 78) u90 90),Z589,Z589⟩,⟨(R Z1653 u88 88),(R (R Z6373 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u127 Z2837 127),Z3632⟩,⟨⟨Z935,(R Z5442 u126 126),Z935,Z935⟩,⟨Z2025,(R Z6648 u118 118),Z2025,Z2025⟩,(R u63 Z3031 63),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R Z5460 u112 112),Z948,Z948⟩,⟨Z2038,(R Z6684 u118 118),Z2038,Z2038⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4419 u90 90) u126 126),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1261,(R (R Z5715 u36 36) u100 100),Z1261,Z1261⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z7293 u24 24) u88 88),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u63 Z3245 63)⟩,⟨⟨Z406,(R (R Z4860 u36 36) u100 100),Z406,Z406⟩,⟨Z1417,Z6112,Z1417,Z1417⟩,⟨(R u113 Z2632 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3433⟩,⟨⟨(R u15 Z620 15),(R Z5096 u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6382 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2849 127),Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4012 u36 36) u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5509 u90 90),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2113 106),(R (R Z6798 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3091⟩,⟨⟨Z244,(R (R Z4516 u36 36) u100 100),Z244,Z244⟩,⟨Z1300,(R (R (R Z5780 u36 36) u100 100) u109 109),Z1300,Z1300⟩,⟨(R Z2476 u46 46),(R (R Z7400 u24 24) u88 88),(R Z2476 u46 46),(R Z2476 u46 46)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z450 65),(R Z4931 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R (R Z6238 u24 24) u88 88),Z1470,Z1470⟩,⟨(R Z2673 u36 36),(R (R Z7554 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3501⟩,⟨⟨(R Z694 u46 46),(R Z5127 u78 78),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1783,Z6416,Z1783,Z1783⟩,(R (R Z2907 u88 88) u118 118),Z3704⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4133 u78 78) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z6947 u24 24) u88 88),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3115⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1369,Z5934,Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1503,(R (R Z6296 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z7641 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨(R u79 Z750 79),(R Z5224 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z6500,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2947 113),Z3761⟩⟩,⟨⟨⟨Z141,(R Z4313 u90 90),Z141,Z141⟩,⟨(R Z1154 u24 24),(R (R Z5614 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,(R (R Z7085 u24 24) u88 88),Z2217,Z2217⟩,(R u63 Z3140 63)⟩,⟨⟨Z357,(R (R (R Z4758 u36 36) u78 78) u100 100),Z357,Z357⟩,⟨Z1399,(R Z6022 u118 118),Z1399,Z1399⟩,⟨(R u113 Z2570 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3357⟩,⟨⟨Z575,(R (R Z5011 u76 76) u126 126),Z575,Z575⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6354 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2779 u22 22) u38 38),Z3593⟩,⟨⟨(R u79 Z792 79),(R (R Z5274 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,Z6576,Z1978,Z1978⟩,(R Z2989 u42 42),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z952,(R (R Z5470 u36 36) u100 100),Z952,Z952⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6712 u118 118),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z200 1),Z4440,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,(R Z5751 u126 126),Z1280,Z1280⟩,⟨Z2314,(R (R Z7310 u24 24) u88 88),Z2314,Z2314⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1429,Z6120,Z1429,Z1429⟩,⟨(R u113 Z2636 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3451⟩,⟨⟨(R u15 Z633 15),(R (R Z5101 u78 78) u126 126),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6391 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2859,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4068 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R (R Z5517 u90 90) u112 112),Z1004,Z1004⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z6803 u24 24) u88 88),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3099⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4572 u36 36) u100 100) u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1310 u18 18),(R (R (R Z5784 u36 36) u100 100) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u49 Z2509 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z460,(R Z4954 u76 76),Z460,Z460⟩,⟨Z1480,Z6252,Z1480,Z1480⟩,⟨Z2684,(R (R (R Z7559 u24 24) u88 88) u118 118),Z2684,Z2684⟩,Z3508⟩,⟨⟨(R u15 Z731 15),(R (R Z5144 u78 78) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z6448,Z1809,Z1809⟩,(R (R Z2911 u88 88) u118 118),Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4144 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z6951 u24 24) u88 88),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3119⟩,⟨⟨(R u79 Z328 79),(R Z4716 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R Z5973 u24 24) u88 88),Z1381,Z1381⟩,⟨(R u113 Z2534 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3320⟩,⟨⟨(R u15 Z524 15),(R Z4980 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1510,Z6310,Z1510,Z1510⟩,⟨(R u113 Z2738 113),Z7767,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3561⟩,⟨⟨(R u79 Z755 79),(R Z5232 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1951 102),Z6532,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u113 Z2956 113),Z3765⟩⟩,⟨⟨⟨Z152,Z4357,Z152,Z152⟩,⟨(R Z1176 u88 88),(R (R Z5653 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,(R (R Z7090 u24 24) u88 88),Z2230,Z2230⟩,Z3182⟩,⟨⟨(R Z378 u24 24),(R (R Z4774 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1403,Z6042,Z1403,Z1403⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7521 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3378⟩,⟨⟨Z581,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z581,Z581⟩,⟨(R Z1627 u24 24),(R (R Z6360 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z2814 63),Z3614⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R Z6596 u118 118),Z2002,Z2002⟩,(R u106 Z3005 106),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u81 81),(R (R Z5499 u109 109) u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z2072 102),(R Z6746 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3073⟩,⟨⟨(R u1 Z211 1),(R Z4468 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5766 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2401,(R (R Z7315 u24 24) u88 88),Z2401,Z2401⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z4910 u76 76) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6136,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2654,(R (R (R Z7544 u24 24) u88 88) u118 118),Z2654,Z2654⟩,Z3458⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z6395 u24 24) u88 88) u118 118),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,Z2873,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4083 u36 36) u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1012 82),(R Z5524 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6819,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3106⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4577 u36 36) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1349,(R (R (R Z5788 u36 36) u100 100) u126 126),Z1349,Z1349⟩,⟨(R u49 Z2515 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z471,(R Z4963 u76 76),Z471,Z471⟩,⟨Z1493,Z6268,Z1493,Z1493⟩,⟨Z2695,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2695,Z2695⟩,Z3521⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),Z6460,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u49 Z2926 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4176 u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5573 u90 90) u112 112),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u106 Z2186 106),(R (R Z6956 u24 24) u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3123⟩,⟨⟨(R u79 Z340 79),(R (R Z4737 u76 76) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,Z5984,Z1390,Z1390⟩,⟨Z2541,(R (R Z7507 u24 24) u88 88),Z2541,Z2541⟩,Z3325⟩,⟨⟨(R u79 Z555 79),(R Z4991 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,Z6328,Z1519,Z1519⟩,(R u113 Z2745 113),Z3572⟩,⟨⟨(R u15 Z761 15),Z5245,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1957 102),Z6548,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2966,Z3774⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4372 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1235,(R (R Z5670 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2240,Z7095,Z2240,Z2240⟩,(R Z3200 u46 46)⟩,⟨⟨Z392,(R Z4813 u90 90),Z392,Z392⟩,⟨Z1407,Z6064,Z1407,Z1407⟩,⟨(R u49 Z2597 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3394⟩,⟨⟨Z586,(R (R Z5052 u76 76) u112 112),Z586,Z586⟩,⟨(R Z1631 u24 24),(R (R Z6368 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2826 63),Z3618⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5430 u90 90) u126 126),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2010,Z6632,Z2010,Z2010⟩,(R u63 Z3023 63),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R Z5505 u112 112) u126 126),Z979,Z979⟩,⟨(R Z2105 u42 42),(R (R Z6793 u24 24) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3085⟩,⟨⟨(R u65 Z226 65),Z4508,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R (R Z5776 u36 36) u100 100),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4923 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z6152,Z1452,Z1452⟩,⟨(R Z2668 u36 36),(R (R Z7549 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3464⟩,⟨⟨Z682,(R (R (R Z5111 u78 78) u90 90) u112 112),Z682,Z682⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6400 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z2885 u24 24),Z3686⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4104 u76 76) u109 109),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1046 u22 22),(R (R Z5531 u90 90) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2171 106),(R Z6876 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3111⟩,⟨⟨(R u15 Z302 15),(R (R Z4583 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1363,Z5890,Z1363,Z1363⟩,⟨(R u49 Z2524 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z484 u42 42),(R (R Z4967 u76 76) u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1497,(R Z6288 u118 118),Z1497,Z1497⟩,⟨(R Z2699 u100 100),(R Z7621 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3536⟩,⟨⟨(R u79 Z746 79),(R Z5208 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1886,Z6482,Z1886,Z1886⟩,(R u49 Z2932 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4197 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5606,Z1142,Z1142⟩,⟨Z2198,(R (R Z7068 u24 24) u88 88),Z2198,Z2198⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z346 79),(R Z4749 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,Z5996,Z1395,Z1395⟩,⟨(R u49 Z2546 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3351⟩,⟨⟨Z567,(R (R (R Z5002 u36 36) u76 76) u100 100),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6349 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2775 u22 22),Z3581⟩,⟨⟨(R u15 Z765 15),(R (R Z5269 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z6564 u118 118),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z2978,Z3810⟩⟩,⟨⟨⟨Z179,(R (R (R Z4384 u36 36) u90 90) u100 100),Z179,Z179⟩,⟨Z1248,(R (R Z5711 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2249,(R Z7116 u118 118),Z2249,Z2249⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z402 u88 88),Z4836,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1411,Z6090,Z1411,Z1411⟩,⟨(R u113 Z2621 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3413⟩,⟨⟨Z590,(R (R (R Z5063 u36 36) u78 78) u100 100),Z590,Z590⟩,⟨(R Z1654 u88 88),(R (R Z6374 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2840 127),Z3633⟩,⟨⟨Z937,(R (R Z5444 u36 36) u100 100),Z937,Z937⟩,⟨Z2027,Z6652,Z2027,Z2027⟩,(R u63 Z3036 63),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z949,(R Z5463 u126 126),Z949,Z949⟩,⟨Z2039,Z6688,Z2039,Z2039⟩,(R u127 Z3051 127)⟩,⟨⟨Z194,(R (R Z4420 u90 90) u126 126),Z194,Z194⟩,⟨Z1273,(R (R (R Z5716 u36 36) u100 100) u126 126),Z1273,Z1273⟩,⟨(R u106 Z2271 106),(R (R Z7307 u24 24) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R (R Z6113 u24 24) u88 88),Z1418,Z1418⟩,⟨(R u113 Z2633 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3434⟩,⟨⟨(R u15 Z621 15),(R (R Z5098 u78 78) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6384 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2850 127),Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4052 u76 76) u78 78),Z35,Z35⟩,⟨(R u82 Z998 82),(R Z5510 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u106 Z2119 106),(R (R Z6799 u24 24) u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3093⟩,⟨⟨Z247,(R (R Z4560 u36 36) u100 100),Z247,Z247⟩,⟨Z1301,(R (R (R Z5781 u36 36) u100 100) u109 109),Z1301,Z1301⟩,⟨(R Z2477 u46 46),(R (R Z7401 u24 24) u88 88),(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z452 65),(R Z4935 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R (R Z6240 u24 24) u88 88),Z1471,Z1471⟩,⟨Z2678,(R (R (R Z7555 u24 24) u88 88) u118 118),Z2678,Z2678⟩,Z3503⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5128 u36 36) u78 78) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1786 u36 36),Z6428,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z2908 u88 88) u118 118),Z3706⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4135 u78 78) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2176 106),(R (R Z6948 u24 24) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3116⟩,⟨⟨(R u15 Z315 15),Z4637,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,Z5954,Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3317⟩,⟨⟨(R u15 Z517 15),(R (R Z4976 u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1504,Z6304,Z1504,Z1504⟩,⟨(R u49 Z2707 49),Z7642,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1907 102),Z6508,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u113 Z2952 113),Z3762⟩⟩,⟨⟨⟨Z146,(R Z4315 u90 90),Z146,Z146⟩,⟨Z1167,(R (R Z5615 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2218,(R (R Z7086 u24 24) u88 88),Z2218,Z2218⟩,(R u127 Z3163 127)⟩,⟨⟨Z364,(R (R Z4764 u78 78) u112 112),Z364,Z364⟩,⟨Z1400,Z6028,Z1400,Z1400⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7517 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3359⟩,⟨⟨Z576,(R (R (R Z5013 u36 36) u76 76) u100 100),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6356 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2806,Z3595⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5275 u36 36) u100 100),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1983,Z6580,Z1983,Z1983⟩,(R Z2990 u42 42),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u81 81),(R (R Z5471 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6717 u24 24) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z201 1),Z4448,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5762 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2317 u46 46),(R (R Z7311 u24 24) u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z4904 u76 76) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1438,Z6124,Z1438,Z1438⟩,⟨Z2645,(R (R Z7540 u24 24) u88 88),Z2645,Z2645⟩,Z3452⟩,⟨⟨(R u15 Z634 15),(R (R Z5102 u78 78) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6392 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2860,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4072 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,(R Z5519 u90 90),Z1005,Z1005⟩,⟨(R u106 Z2164 106),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3100⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4573 u36 36) u100 100) u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1314 u18 18),(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u49 Z2510 49),(R (R Z7406 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z462,(R (R (R Z4956 u36 36) u76 76) u100 100),Z462,Z462⟩,⟨Z1482,Z6256,Z1482,Z1482⟩,⟨Z2688,(R (R Z7560 u24 24) u88 88),Z2688,Z2688⟩,Z3510⟩,⟨⟨(R u15 Z732 15),(R (R Z5147 u78 78) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),Z6450,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2912,Z3726⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z6952 u24 24) u88 88),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3120⟩,⟨⟨(R u79 Z331 79),(R (R Z4720 u112 112) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R (R Z5974 u24 24) u88 88),Z1382,Z1382⟩,⟨(R u113 Z2535 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3321⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1512,Z6312,Z1512,Z1512⟩,⟨(R u113 Z2739 113),(R Z7768 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3563⟩,⟨⟨(R u79 Z757 79),(R (R Z5234 u90 90) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6536,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u113 Z2958 113),Z3767⟩⟩,⟨⟨⟨Z158,Z4359,Z158,Z158⟩,⟨(R Z1177 u88 88),(R (R (R Z5667 u36 36) u100 100) u109 109),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,(R (R Z7092 u24 24) u88 88),Z2236,Z2236⟩,Z3188⟩,⟨⟨(R Z379 u24 24),(R (R Z4803 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1404,(R (R Z6046 u24 24) u88 88),Z1404,Z1404⟩,⟨Z2594,(R (R Z7522 u24 24) u88 88),Z2594,Z2594⟩,Z3380⟩,⟨⟨Z582,(R (R (R Z5018 u36 36) u76 76) u100 100),Z582,Z582⟩,⟨(R Z1628 u24 24),(R (R Z6362 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z2815 63),Z3615⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5419 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2004,Z6600,Z2004,Z2004⟩,(R (R Z3013 u90 90) u126 126),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u81 81),(R Z5501 u109 109),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6765 u24 24) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3079⟩,⟨⟨(R u1 Z213 1),(R (R Z4476 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1287 u81 81),(R (R (R Z5767 u36 36) u100 100) u126 126),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7317 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1445 u76 76),Z6140,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2656,(R (R Z7545 u24 24) u88 88),Z2656,Z2656⟩,Z3460⟩,⟨⟨Z676,(R (R Z5107 u78 78) u90 90),Z676,Z676⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z6396 u24 24) u88 88) u118 118),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R Z2882 u24 24),Z3670⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1021 u88 88),(R Z5526 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z6827 u118 118),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3108⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4579 u36 36) u100 100),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1350,(R (R Z5870 u112 112) u126 126),Z1350,Z1350⟩,⟨(R u49 Z2516 49),Z7436,(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z481 u42 42),(R Z4964 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1494,Z6272,Z1494,Z1494⟩,⟨(R Z2696 u100 100),Z7567,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3522⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6472,Z1817,Z1817⟩,(R u49 Z2927 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4180 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5576 u90 90) u126 126),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2189,(R (R (R Z6957 u24 24) u88 88) u118 118),Z2189,Z2189⟩,Z3124⟩,⟨⟨(R u79 Z341 79),(R Z4738 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,Z5986,Z1392,Z1392⟩,⟨(R u49 Z2542 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3326⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),Z6332,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R Z2750 u118 118),Z3575⟩,⟨⟨(R u15 Z762 15),(R (R Z5248 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6552,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z2969,Z3793⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4376 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1236,(R (R (R Z5671 u36 36) u100 100) u126 126),Z1236,Z1236⟩,⟨Z2241,Z7096,Z2241,Z2241⟩,(R Z3201 u46 46)⟩,⟨⟨Z394,(R Z4815 u90 90),Z394,Z394⟩,⟨Z1408,Z6068,Z1408,Z1408⟩,⟨(R u49 Z2598 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨Z587,(R (R (R Z5053 u76 76) u112 112) u126 126),Z587,Z587⟩,⟨Z1644,(R (R Z6370 u24 24) u88 88),Z1644,Z1644⟩,Z2829,Z3619⟩,⟨⟨Z917,(R Z5439 u112 112),Z917,Z917⟩,⟨Z2013,Z6636,Z2013,Z2013⟩,(R u63 Z3024 63),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z5506,Z980,Z980⟩,⟨(R Z2107 u42 42),(R (R Z6794 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3086⟩,⟨⟨(R u65 Z237 65),(R Z4512 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,(R (R Z5777 u36 36) u100 100),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7389,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z446 65),(R Z4924 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1454,(R Z6164 u118 118),Z1454,Z1454⟩,⟨(R Z2670 u36 36),(R (R (R Z7550 u24 24) u88 88) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3465⟩,⟨⟨Z685,(R (R Z5112 u78 78) u90 90),Z685,Z685⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6408,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2891,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4108 u76 76) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1048 u22 22),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2172 106),(R (R Z6887 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3112⟩,⟨⟨(R u15 Z305 15),(R (R Z4584 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R (R Z5898 u24 24) u88 88),Z1364,Z1364⟩,⟨(R u113 Z2525 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z4968 u76 76) u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1499,Z6292,Z1499,Z1499⟩,⟨Z2700,Z7634,Z2700,Z2700⟩,Z3539⟩,⟨⟨(R u79 Z747 79),(R (R Z5212 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R Z6488 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2940 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4199 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R Z5609 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2204,(R (R Z7082 u24 24) u88 88),Z2204,Z2204⟩,(R u63 Z3128 63)⟩,⟨⟨Z349,(R Z4753 u78 78),Z349,Z349⟩,⟨Z1396,Z6000,Z1396,Z1396⟩,⟨(R u49 Z2547 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3352⟩,⟨⟨Z569,(R (R Z5008 u76 76) u112 112),Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6350 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2776 u22 22) u38 38),Z3587⟩,⟨⟨(R u15 Z766 15),(R (R Z5271 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6566,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R Z2986 u42 42),Z3811⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4392 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1254,(R (R (R Z5712 u36 36) u100 100) u109 109),Z1254,Z1254⟩,⟨Z2252,Z7117,Z2252,Z2252⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z4849 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1412,(R Z6094 u118 118),Z1412,Z1412⟩,⟨(R u113 Z2622 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3417⟩,⟨⟨Z591,(R (R Z5069 u78 78) u112 112),Z591,Z591⟩,⟨(R Z1656 u88 88),(R (R Z6376 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2841 127),Z3635⟩,⟨⟨Z940,(R Z5450 u112 112),Z940,Z940⟩,⟨Z2028,Z6656,Z2028,Z2028⟩,(R u63 Z3037 63),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25698 ok25698)
