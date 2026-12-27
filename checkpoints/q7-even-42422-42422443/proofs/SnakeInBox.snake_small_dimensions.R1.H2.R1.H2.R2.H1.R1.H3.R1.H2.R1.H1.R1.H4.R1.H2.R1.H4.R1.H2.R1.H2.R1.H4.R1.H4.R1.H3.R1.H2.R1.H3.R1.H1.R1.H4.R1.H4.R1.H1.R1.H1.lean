import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 12348489770) (lf 57349)) (node (lf 88859811120682653817520134) (lf 810733700471226396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625469003) (lf 864793388674187322) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194345) (lf 134155385667676) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885787659) (lf 109955994943523) (lf 7969876246530466807864) (lf 2885787659)) (node (lf 1387141674337476658) (lf 95663149137960) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 12618104419557713690646) (lf 981894675970031688) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846250171) (lf 882780301003620360) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 1080977173353726030) (lf 108864805060676) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 8053751848) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 105015306240012) (lf 139103053766813) (lf 139103053766813)) (node (lf 3383707) (lf 120952453562380) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 819734305072136208) (lf 1098997070427783250) (lf 1286173)) (node (lf 7896134315035445444742) (lf 7527136372163099492404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 882810542271004722) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277117) (lf 111060607123476) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597587) (lf 3219847) (lf 134154512121898) (lf 1597587)) (node (lf 10920940896786378440712) (lf 7527109337371195686940) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 927843785873408058) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 666607515668217864) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 878300895061114926) (lf 16376070200) (lf 5301739535)) (node (lf 65424633258023) (lf 1135006070465789992) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 112158239785036) (lf 8120901719) (lf 8120901719)) (node (lf 1056891) (lf 8560280116893024223240) (lf 1056891) (lf 1056891))) (node (node (lf 1237127) (lf 131954482544752) (lf 945863681135755332) (lf 1237127)) (node (lf 1581121) (lf 9297969756748374245422) (lf 1581121) (lf 1581121)) (node (lf 193522637144096) (lf 1004393986301149204) (lf 193522637144096) (lf 193522637144096)) (node (lf 3522833) (lf 111057922768908) (lf 3522833) (lf 3522833))) (node (node (lf 120957017759898) (lf 864770301345923088) (lf 120957017759898) (lf 120957017759898)) (node (lf 12101460469257547055112) (lf 918833288083767348) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131957033582820) (lf 105015709368376) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211591) (lf 828753594659717158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 107212047712272) (lf 1098986073163857970) (lf 1006706695)) (node (lf 1433745) (lf 7896107269240841109532) (lf 1433745) (lf 1433745)) (node (lf 50033483997203) (lf 918839882737614912) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986667575) (lf 1044909887320309768) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 107214464286772) (lf 13153894460) (lf 1224996691971784716)) (node (lf 66524279136309) (lf 1135009369000722472) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 1080983764853276756) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 134150350864396) (lf 2023663) (lf 2023663))) (node (node (lf 14563942549) (lf 819734300642836496) (lf 8117513257211776352326) (lf 14563942549)) (node (lf 680003) (lf 900815591039369262) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 122605479493652) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 120953527566348) (lf 3227943) (lf 3227943))) (node (node (lf 1564827) (lf 1080943082922999824) (lf 1564827) (lf 1564827)) (node (lf 1044945627757707400) (lf 7084387493895012302902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930661) (lf 14966882372) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293523) (lf 945847186716327974) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541129293831) (lf 878301993364799516) (lf 8117540267814424346674) (lf 22541129293831)) (node (lf 102816619602099) (lf 1080949679992766492) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 8855401031261475225664) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070709319761976) (lf 828737105475076104) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14161191059) (lf 105561169879104) (lf 15570108476) (lf 14161191059)) (node (lf 33539064487979) (lf 109959216431144) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 1004400582565707784) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056833) (lf 972875381952888844) (lf 1056833) (lf 1056833))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 134153975464010) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 6863008549512073887796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 105015306240042) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 1098976175545794580) (lf 3506479) (lf 3506479))) (node (node (lf 10805813393) (lf 963856087935942684) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 7600977392753112088630) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 134155385520202) (lf 16175194343) (lf 16175194343)) (node (lf 3514795) (lf 118758396592166) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3457393) (lf 111055640952874) (lf 90119)) (node (lf 127005875298439) (lf 9297969746852769595420) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458639373) (lf 7527172404258653405242) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896979) (lf 666607512983797768) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624270987) (lf 112163272884264) (lf 1098986073566511160) (lf 13624270987)) (node (lf 101716973740181) (lf 1135002771930857512) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 963880279473832008) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019261) (lf 8560181037701221892104) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99516339626131) (lf 131948912214051) (lf 7748542345840383574084) (lf 99516339626131)) (node (lf 11658900736126696767540) (lf 1135024762163740712) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138553297944732) (lf 12818284556) (lf 138553297944732) (lf 138553297944732)) (node (lf 3260681) (lf 909834881834975244) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 7527109330774125920272) (lf 990910672525819992) (lf 51129237020685)) (node (lf 1646665) (lf 8043645206227906461748) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 1004418177570586674) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408193) (lf 120956211920916) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 134155988697130) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 9297996768450533867548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1504262753983447054) (lf 963872582892437562) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104664461493) (lf 1098959682065825800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745239183) (lf 107214061338670) (lf 8117540271112959230008) (lf 11745239183)) (node (lf 101717107957927) (lf 918834384642424872) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 981896877006602316) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007727) (lf 1099005861554880520) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 6715317483540607893520) (lf 972885278900027460) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 8855256906177794457646) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 860288693830090772) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 14764703756) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 900799095949033488) (lf 270351) (lf 270351)) (node (lf 119310502125765) (lf 963869282075836468) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033566408) (lf 122608700391484) (lf 131957033566408) (lf 131957033566408)) (node (lf 3162443) (lf 97867675353126) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 878307490117713936) (lf 7748542335944778924082) (lf 4765048839)) (node (lf 1974465) (lf 9298059818845317169180) (lf 1974465) (lf 1974465)) (node (lf 102158438002440724053245970) (lf 9298077853035035983936) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 7305712368694143107080) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170760) (lf 981891933365026870) (lf 1044942872669356092) (lf 87970662170760)) (node (lf 35737953542185) (lf 105558753935400) (lf 35737953542185) (lf 35737953542185)) (node (lf 120410684874907) (lf 138546787582036) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 909818389160312844) (lf 1958079) (lf 1958079))) (node (node (lf 12416458889) (lf 918813493921382416) (lf 134153707028550) (lf 12416458889)) (node (lf 1728707) (lf 918829989548884014) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1004400584578973734) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 16375447564) (lf 3424553) (lf 3424553))) (node (node (lf 1826967) (lf 8855419019271705673744) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 837769594302578742) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 134153573490756) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408215) (lf 91266713354278) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926016521) (lf 107212853379100) (lf 1098999267303587890) (lf 40134926016521)) (node (lf 133603213615283) (lf 981870488727535644) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076869) (lf 1080969471739166784) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255332443) (lf 972852292208787464) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161240211) (lf 927851487487967304) (lf 990907372917112892) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 963882476215304232) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820749) (lf 1004410478170505224) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569216) (lf 12348489740) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 6107127819) (lf 7379508356586416799760) (lf 16376283218) (lf 6107127819)) (node (lf 47833655336967) (lf 819754093865517108) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 14965768234) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 7748461254658811691028) (lf 3277107) (lf 3277107))) (node (node (lf 12953329809) (lf 6641611578635998052380) (lf 12953329809) (lf 12953329809)) (node (lf 120410416439435) (lf 927841586850152502) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 14967079004) (lf 16040911055) (lf 16040911055)) (node (lf 3228003) (lf 1098993768940060710) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 134153572483114) (lf 1106053)) (node (lf 126456052375686) (lf 7527091322972686172188) (lf 126456052375686) (lf 126456052375686)) (node (lf 12249124504285601153036) (lf 9298059835337991585850) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7718199347) (lf 882780298318807048) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 117660831105064) (lf 7969903268128231079992) (lf 15944059559941)) (node (lf 134702322573461) (lf 900818886352863272) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 9298239987019668127816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 127552476479496) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 99516339626117) (lf 138551552344148) (lf 1098989372906750020) (lf 99516339626117)) (node (lf 532543) (lf 1135039055815114792) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 1564684) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 1044942872669356044) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 9297996761853464100880) (lf 134154914988120) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 7527172400960118521908) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 122607492759602) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 1098993767732101140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 8117396152626348228658) (lf 4630683653)) (node (lf 61026049810471) (lf 864776895999770652) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 1135009369001230394) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706416615604) (lf 8117315064743311228936) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 8560280143281303289912) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 100063611633704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 981897974504915022) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 828743699054886924) (lf 2105591) (lf 2105591))) (node (node (lf 10134659209) (lf 7526974222785304559632) (lf 1098999268511547460) (lf 10134659209)) (node (lf 12953526433) (lf 8855274920576303972398) (lf 12953526433) (lf 12953526433)) (node (lf 106994141370981130044981282) (lf 1004410478975811604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 990907372917112844) (lf 3490077) (lf 3490077))) (node (node (lf 10551816850932691550222) (lf 9298059812248247402512) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 119310502125705) (lf 1135006070466052148) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742763) (lf 122609640030268) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 7231952430489609371686) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 118759201898546) (lf 13355786375)) (node (lf 32439284441139) (lf 8043699236229295472668) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 8855365002464456196160) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440295481) (lf 801715507710803976) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 107214866645050) (lf 13288128572) (lf 5570207763)) (node (lf 11511056563710617616424) (lf 105561169854504) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956933029609626) (lf 1135039055815180400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 91266713174028) (lf 8658067569) (lf 8658067569))) (node (node (lf 828750302433935496) (lf 1080943082922639376) (lf 16376217674) (lf 828750302433935496)) (node (lf 97926090784102505085681668) (lf 981880382318870574) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 1004411579695415334) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 1098969578475929620) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 783712100156768284) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 864791189650931766) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314358860) (lf 1004421477447696454) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3473755) (lf 7969876236634862157862) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205152083120300036) (lf 1135014318951071772) (lf 990893079265771576) (lf 9740205152083120300036)) (node (lf 1089971177462849682) (lf 1134992876326813724) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12544200349672429731908) (lf 918844280784126024) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8255135803) (lf 134149545885704) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004465171) (lf 963882483530252364) (lf 134154914824252) (lf 29139004465171)) (node (lf 1126004372998078618) (lf 1135019264605519912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241755165) (lf 1004418174752014344) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1044936275599491084) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 8855247882485865283600) (lf 16376332376) (lf 12550643867)) (node (lf 118211393167559) (lf 7084387492795500675124) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 122609640030250) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1098979474080727060) (lf 3424565) (lf 3424565))) (node (node (lf 1482885) (lf 783712102706954268) (lf 1482885) (lf 1482885)) (node (lf 8043708269824413548682) (lf 8855401025763917086774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 1998911) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 8560280133385698639910) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 14496235562) (lf 1138823)) (node (lf 57728185999369) (lf 819740902141902876) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758972100) (lf 8855355991966666555450) (lf 13758972100) (lf 13758972100)) (node (lf 16443662515) (lf 1044909887320064008) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 8053612584) (lf 118759604551736) (lf 1171471)) (node (lf 16443154581) (lf 963869282075574312) (lf 16443154581) (lf 16443154581)) (node (lf 5973401685) (lf 927853681478058060) (lf 5973401685) (lf 5973401685)) (node (lf 140754468946164) (lf 1098993766926794760) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659603) (lf 1135024766928781398) (lf 127556503011396) (lf 5838659603)) (node (lf 1581247) (lf 7527082325669036064814) (lf 1581247) (lf 1581247)) (node (lf 193522637176920) (lf 127556167467020) (lf 193522637176920) (lf 193522637176920)) (node (lf 3408145) (lf 134153706717196) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682645) (lf 864770298930003984) (lf 134155988729960) (lf 121506840682645)) (node (lf 48933166948361) (lf 9298059832039456702516) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751456828358694338600) (lf 882810542673657912) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 1098999265290321940) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1220741) (lf 112163272884259) (lf 107764085456946) (lf 1220741)) (node (lf 11745419407) (lf 864776898415689756) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 7896107289032050409536) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 74770817564680) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 107214463991860) (lf 1099005864776106040) (lf 1187857)) (node (lf 9076653868811560468630) (lf 918836583665713192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388745191374874) (lf 981902372551442516) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 9932275724) (lf 2056439) (lf 2056439))) (node (node (lf 14563860617) (lf 702640714760290320) (lf 118760544075846) (lf 14563860617)) (node (lf 1597507) (lf 864786791604420654) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1004418175557320724) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 1044953867785797644) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 8043699229632225706000) (lf 1564833) (lf 1564833)) (node (lf 128106595131529) (lf 9298140896832749518900) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 14966161468) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 828753598149492774) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 85766403588124) (lf 16376021042) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 927827293198991388) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 981890277923520576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259417144) (lf 101164197019656) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 107215269298240) (lf 111057922768956) (lf 5570453523)) (node (lf 12953526455) (lf 109956800512040) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 1004384089891045384) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 828760191729549324) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320429704) (lf 7379481334988652527632) (lf 972888577434910794) (lf 972878685320429704)) (node (lf 125907840344261) (lf 963865985822670894) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 1004423674323501094) (lf 2007269) (lf 2007269)) (node (lf 3326251) (lf 1044916484390076436) (lf 3326251) (lf 3326251))) (node (node (lf 4362346513) (lf 864776894657396764) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 7527172402059630149686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 14966931530) (lf 7584211023) (lf 7584211023)) (node (lf 3408225) (lf 7969885243834116915238) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 107214597963816) (lf 7305793459875714990136) (lf 9731907717)) (node (lf 33538930286643) (lf 864786790262095912) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 918844283200045128) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 7748515291257270468616) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 1135019269370642508) (lf 127550597431356) (lf 10182836931262867980292)) (node (lf 68723839311931) (lf 1135020364117164072) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 105014500835340) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 111055640952844) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 15570141288) (lf 12550627467)) (node (lf 118210990497927) (lf 8855274923874838855732) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 16376389674) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 134150351192084) (lf 3326265) (lf 3326265))) (node (node (lf 30239724216359) (lf 6862999529118679597084) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1135007169977974838) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171752) (lf 134155385585746) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178861) (lf 97860561813546) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 972878680487821354) (lf 90117)) (node (lf 100617059360903) (lf 8043591149838238384156) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 8855301948771138011194) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952553) (lf 127556167499880) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 109955995164712) (lf 8117450199120411656248) (lf 5033271307)) (node (lf 1387141674136125460) (lf 981880382318559272) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 119311441748167) (lf 1080973869248577608) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 1098986070345285640) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156100) (lf 1135020368882270286) (lf 7969885260326791331908) (lf 10182981059645553156100)) (node (lf 68723839311925) (lf 138546787287080) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 122607492284428) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178761) (lf 127550328635404) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 9297978747454954586128) (lf 1098999269451071570) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 7600923348458071916596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1004410480989077554) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326269) (lf 7969903248337021779988) (lf 3326269) (lf 3326269)))) (node (node (node (lf 873778601320824964) (lf 3375485) (lf 1044953867785797674) (lf 873778601320824964)) (node (lf 1333122668064743432) (lf 837755298235498524) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 61028197556295) (lf 1080966172667183162) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 7969939296925250109496) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 837769590141796392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 1135019264605585484) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056887) (lf 990866692060708872) (lf 1056887) (lf 1056887))) (node (node (lf 1499287) (lf 702640709391581200) (lf 1098993770953326660) (lf 1499287)) (node (lf 35738222010401) (lf 6863008546213539004462) (lf 35738222010401) (lf 35738222010401)) (node (lf 843877) (lf 105013292908564) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 134153975185420) (lf 3178773) (lf 3178773))) (node (node (lf 120956816408724) (lf 9298023783451228373008) (lf 120956816408724) (lf 120956816408724)) (node (lf 12101532526851584983048) (lf 9298077846437966217268) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1080992019110461640) (lf 134153237889080) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293511) (lf 91263491981350) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 878297594512916496) (lf 108863597101106) (lf 1543577607)) (node (lf 1974447) (lf 8043681221830785957916) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 8043699256020504772672) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 74774038790152) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 918841538581725238) (lf 945863679390810172) (lf 1224996691971784712)) (node (lf 35737953558569) (lf 900825483422728232) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 1135026961187029076) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 828753594659684364) (lf 2023647) (lf 2023647))) (node (node (lf 12416360585) (lf 837748699420753936) (lf 8560262136579375169606) (lf 12416360585)) (node (lf 1614019) (lf 9298059828740921819182) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 134155385077780) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 134155183292428) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 79172890951696) (lf 1826971) (lf 1826971)) (node (lf 8560262138234951729288) (lf 7527109351664846848054) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722662989) (lf 1004418178778546244) (lf 62129722662989) (lf 62129722662989)) (node (lf 3375445) (lf 972868784883204134) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133315338247) (lf 878307490923020316) (lf 972875383295377458) (lf 40133315338247)) (node (lf 100617462112403) (lf 85769960718364) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995625029) (lf 963875881427320896) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 1098979473275420680) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 107215269593152) (lf 884796) (lf 12013723795)) (node (lf 67624059232299) (lf 1135017065582231592) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398294557) (lf 860288693024784392) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050865) (lf 101159096745996) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 783705508053106704) (lf 118761349382226) (lf 6107144219)) (node (lf 1026930679425286276) (lf 7084369478396991160372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 122607492284458) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 828743699323617300) (lf 3522863) (lf 3522863))) (node (node (lf 12953329821) (lf 1080949679992406044) (lf 12953329821) (lf 12953329821)) (node (lf 120410282221707) (lf 918834385179476022) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 14966997074) (lf 16175194319) (lf 16175194319)) (node (lf 3539297) (lf 127554489745446) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155655) (lf 3482023) (lf 491562) (lf 155655)) (node (lf 100067236438150) (lf 6863008536317934354460) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928551661581) (lf 900822185693216826) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 747672307484426248) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 113254932701224) (lf 108863999754296) (lf 13624369291)) (node (lf 134702591025331) (lf 819754091852234792) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 9298122893429356281928) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889492541) (lf 909801898767892488) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312389) (lf 131948912214083) (lf 7969903274725300846660) (lf 10537312389)) (node (lf 11658900734477227950108) (lf 1080983764853276712) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1135028616763637916) (lf 107764957872140) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3293449) (lf 13153894412) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 837748701165731856) (lf 1098999269853724760) (lf 51131384569877)) (node (lf 48933166964805) (lf 8855301945472603127860) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 972882534818578482) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440961) (lf 127553281785876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 16375447594) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 7379562406379015110684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 981886981401952314) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 747672307753074696) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 8560262128882793775160) (lf 13892722831)) (node (lf 101717107957911) (lf 927841584031383592) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 9298140910026889052236) (lf 8120901705) (lf 8120901705)) (node (lf 974959) (lf 134149546278920) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 6862891436130552741904) (lf 1098997069488259140) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 819750797746552878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 1004403881905946644) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 15570108428) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 8043681215233716191248) (lf 221207) (lf 221207)) (node (lf 128106595147973) (lf 981883680853753908) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 516156) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 8117369124431514189862) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 900827137522073616) (lf 7969903264829696196658) (lf 9597689991)) (node (lf 1974417) (lf 7600977378459460927516) (lf 1974417) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 927847081992372288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 97865662087176) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 107759387836476) (lf 1204243)) (node (lf 66524816023605) (lf 963875879145439272) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 1080981566367072342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 11140382732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14563942537) (lf 79170474672144) (lf 118760812511306) (lf 14563942537)) (node (lf 1613893) (lf 927837186387722286) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437)) (node (lf 3457321) (lf 6567788569145960087572) (lf 3457321) (lf 3457321))) (node (node (lf 1564815) (lf 981863891657768976) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 7379562420672666271798) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429734148749317144652) (lf 134155385471044) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424599) (lf 134151559151654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 963877533110681628) (lf 1044932977333436466) (lf 9740205138888510980100)) (node (lf 102816619585683) (lf 9298140883638609985564) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 9298239982621621616704) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255332411) (lf 990866690986704904) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161436819) (lf 1080973874818842696) (lf 134154512121916) (lf 14161436819)) (node (lf 138001260109979) (lf 981896874993221672) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 1004411577682149384) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 945857082320945164) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 7527082309176361648144) (lf 120960775323736) (lf 6107389979)) (node (lf 47834057990151) (lf 8855256909476329340980) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 107764957872170) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 7969822183543728963604) (lf 3309875) (lf 3309875))) (node (node (lf 319523) (lf 6862972507520915324956) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 1080963973643927606) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 15570821224) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 8560262118987189125158) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 13288128554) (lf 1138821)) (node (lf 31338833174537) (lf 7600878299267658596380) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849541) (lf 7600977394952135344186) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 909801896485683208) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 119852807774248) (lf 8117477220718175928376) (lf 42333143965709)) (node (lf 12416622741) (lf 918833285130780712) (lf 12416622741) (lf 12416622741)) (node (lf 9076798002144061472918) (lf 1135017065582624840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 9127690248) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 981902379597906006) (lf 115461874925636) (lf 810733704834072708)) (node (lf 516155) (lf 138546787581992) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 1826828) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 107759387836428) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 7379562399781945344016) (lf 1044956067077619804) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 900818887158333492) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 134155385323570) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 8117540251321749930004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 1098979476093993010) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 7896071240443822080028) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 7527172407557188288576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 747672312182259720) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706439) (lf 900818886352863267) (lf 990893080339775544) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 1135007169977434152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 1080977167783460942) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 81367887151116) (lf 2105583) (lf 2105583))) (node (node (lf 12416376981) (lf 702640712344371216) (lf 1044942872938086468) (lf 12416376981)) (node (lf 17248559289) (lf 837765196256067630) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 115455969345548) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 7600977371862391160848) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 963869284357554228) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 118760074313788) (lf 7449960491) (lf 7449960491)) (node (lf 3391821) (lf 101166210285606) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 120958225186866) (lf 11208351879)) (node (lf 63225878454323) (lf 8855355975473992138780) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089990970954113218) (lf 927847084408291392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440164409) (lf 828737102253850632) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3422740499) (lf 900827140743299136) (lf 972886377069330492) (lf 3422740499)) (node (lf 11511308769138242388008) (lf 1135012667535654952) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9224371956382669815962) (lf 122606687084582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056893) (lf 101158828195852) (lf 1056893) (lf 1056893))) (node (node (lf 972865490509791368) (lf 79172890591248) (lf 7969939306820854759498) (lf 972865490509791368)) (node (lf 97926681079912863791333380) (lf 1080959575597416494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 14966636582) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 909808493555695636) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 810733698323644444) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 8855301946572114755638) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 1004423676470984774) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 8117450189224807006246) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9731907719) (lf 98959536488483) (lf 1044936275599523896) (lf 9731907719)) (node (lf 1089973376486105234) (lf 810743593928343592) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12544200349672429731860) (lf 7896125307828606435400) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980599027) (lf 7305793433487435923464) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190509587) (lf 981896882039767116) (lf 1044956066809086012) (lf 46731190509587)) (node (lf 137451705688218) (lf 113255335444520) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369885) (lf 1044940126038065160) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 101162317971468) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 810727105817378832) (lf 127558113624156) (lf 14698127515)) (node (lf 127007486189767) (lf 7379535397975390371892) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 118760074313770) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 9932603412) (lf 3359031) (lf 3359031))) (node (node (lf 1876149) (lf 8855220867485170778140) (lf 1876149) (lf 1876149)) (node (lf 8634004080183119200394) (lf 963870383869182006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 1999039) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228009) (lf 1098999266498281510) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 15570108458) (lf 1204359)) (node (lf 1333096278779019272) (lf 9297978754052024352796) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14765629642) (lf 918836586618650682) (lf 14765629642) (lf 14765629642)) (node (lf 16577880275) (lf 74774038544392) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 138546786926627) (lf 120958627840056) (lf 1140973579)) (node (lf 1098979476296319124) (lf 981883680853491752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603593) (lf 963882476215369804) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754468946140) (lf 8560262102494514708488) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5838659591) (lf 1080983770423492698) (lf 13154222148) (lf 5838659591)) (node (lf 1564859) (lf 810743596075876398) (lf 1564859) (lf 1564859)) (node (lf 193520221224992) (lf 14966161420) (lf 193520221224992) (lf 193520221224992)) (node (lf 3440913) (lf 13556596748) (lf 3440913) (lf 3440913))) (node (node (lf 87971467575444) (lf 7896071233846752313360) (lf 87971467575444) (lf 87971467575444)) (node (lf 57729259970569) (lf 918833285667848244) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1004410481391730744) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 1044916484659019796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 117660831105059) (lf 7748515314347014651954) (lf 13221666949)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 50033618231379) (lf 8855337980866691924032) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 882780298319052808) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 963877534721294388) (lf 134152767504440) (lf 9346855575561)) (node (lf 1515577) (lf 102260219002920) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191309338) (lf 1080981565829988436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 972858889278226444) (lf 2056431) (lf 2056431))) (node (node (lf 14564139159) (lf 9297861653864642740240) (lf 127556637229126) (lf 14564139159)) (node (lf 565315) (lf 864786794020339758) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 972882532805312532) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 118754504278028) (lf 3522847) (lf 3522847))) (node (node (lf 1826977) (lf 8855355968876922372112) (lf 1826977) (lf 1826977)) (node (lf 128107668906121) (lf 1080962874669400116) (lf 128107668906121) (lf 128107668906121)) (node (lf 137454927306954) (lf 16376389692) (lf 137454927306954) (lf 137454927306954)) (node (lf 3490127) (lf 1098979475288686630) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 107212853018652) (lf 8117513246216660074546) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 9298086840443081441308) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 1080969471202066496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 7969822176946659196936) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10134659219) (lf 981891934036115520) (lf 14093533244) (lf 10134659219)) (node (lf 12953526453) (lf 963880277192015912) (lf 12953526453) (lf 12953526453)) (node (lf 8389369947) (lf 1004393985495842824) (lf 8389369947) (lf 8389369947)) (node (lf 8658034753) (lf 882803388063301644) (lf 8658034753) (lf 8658034753))) (node (node (lf 972878685320413320) (lf 7527055287578597376016) (lf 1098997069890912330) (lf 972878685320413320)) (node (lf 112713432342661) (lf 981880384332185646) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876165) (lf 122606687453222) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 7231925398996240449556) (lf 3359023) (lf 3359023))) (node (node (lf 270353) (lf 900805692213231644) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 900819986669961270) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 891803992932794406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490004101) (lf 105557411561507) (lf 7453367412465659838520) (lf 13490004101)) (node (lf 31339638579221) (lf 900815587817930792) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 9298077857433082495048) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16846315739) (lf 7969876220142187741192) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 113262784577614) (lf 134155988697148) (lf 10182981046450943836164)) (node (lf 33539064504349) (lf 117653516222504) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718491165) (lf 122606686879756) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 491532) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 7379517363785671557136) (lf 16376463464) (lf 14698111115)) (node (lf 127008023109831) (lf 837768494790950964) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 860288695843356722) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 107762072190996) (lf 3359035) (lf 3359035))) (node (node (lf 30239724199943) (lf 7084360458003596869660) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688581) (lf 7379562422871689527354) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 118760074477656) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195245) (lf 882803388063301674) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 1044936275599491114) (lf 155653)) (node (lf 127005875364007) (lf 8855247889082935050268) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 864793391090106426) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753663541480) (lf 134155989409896) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885902347) (lf 109964249595944) (lf 8560172056890246201400) (lf 2885902347)) (node (lf 1387141674337476628) (lf 1080959575597105192) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 135804250415315) (lf 109959216529480) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 108860778528776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 117660831105108) (lf 8560181070686570725444) (lf 10537312403)) (node (lf 68723839311901) (lf 1080981565829988392) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944780) (lf 105015708942348) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211529) (lf 7248248844) (lf 3211529) (lf 3211529))) (node (node (lf 51131384602653) (lf 7084387473004291375120) (lf 1099005866520936530) (lf 51131384602653)) (node (lf 8486466154191170060422) (lf 864790090139303988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 1004411580500721714) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 909808495837659156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391869) (lf 134154914824234) (lf 1089541)) (node (lf 58827831894059) (lf 8855274910680699322396) (lf 58827831894059) (lf 58827831894059)) (node (lf 1504245711217672206) (lf 102262635135034) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 9224480056519836713138) (lf 8117233999950018412552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 918841538044854318) (lf 8117513249515194957880) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 864791188308672552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 8855401037858544992332) (lf 5973385289) (lf 5973385289)) (node (lf 1056879) (lf 1098999264485015560) (lf 1056879) (lf 1056879))) (node (node (lf 1761431) (lf 6420169578360718196752) (lf 8117540277710028996676) (lf 1761431)) (node (lf 70922862567481) (lf 7379517380278345973806) (lf 70922862567481) (lf 70922862567481)) (node (lf 876645) (lf 860285395295158292) (lf 876645) (lf 876645)) (node (lf 3227925) (lf 14093533196) (lf 3227925) (lf 3227925))) (node (node (lf 120957017759892) (lf 7527172381168909221904) (lf 120957017759892) (lf 120957017759892)) (node (lf 12101532535098123534344) (lf 927840487338524724) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108541542600) (lf 134155385372728) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424585) (lf 11140415526) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 878300893047848976) (lf 8117459203021131530290) (lf 2617319431)) (node (lf 16174817455) (lf 8855337961075482624028) (lf 16174817455) (lf 16174817455)) (node (lf 63227757748243) (lf 8855355995265201438784) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 134149545738248) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 927848737836482614) (lf 972885277557686332) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 918839882200645672) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 131949449314388) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 91263491948556) (lf 2023615) (lf 2023615))) (node (node (lf 14563844233) (lf 864770297587630096) (lf 1098997069622476870) (lf 14563844233)) (node (lf 1630403) (lf 918829987132964910) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 105014500868134) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 127550597431308) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 1044953874296258696) (lf 7600896327959819272246) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 107764958199876) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391829) (lf 990883183661121574) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541129293829) (lf 900827138327379996) (lf 1098997068280299570) (lf 22541129293829)) (node (lf 133602945179827) (lf 1134992876326518812) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 8855419045659984740416) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 882780298319200264) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 1998908) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 927853678659469352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 105012487749640) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050817) (lf 882806686598234124) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959644179) (lf 9297942718657935556624) (lf 127557442535506) (lf 3959644179)) (node (lf 1026932878448541828) (lf 7379517383576880857140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 105015708942378) (lf 7986798631) (lf 7986798631)) (node (lf 3162419) (lf 7231952420594004721684) (lf 3162419) (lf 3162419))) (node (node (lf 1319057) (lf 85769960357916) (lf 1319057) (lf 1319057)) (node (lf 129206375243915) (lf 8855355989767643299894) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943823) (lf 14967046232) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 11140956198) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 16375054378) (lf 155659)) (node (lf 126456052433063) (lf 7084369465202851627036) (lf 126456052433063) (lf 126456052433063)) (node (lf 59929625468941) (lf 8855337977568157040698) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332435) (lf 828737101985054728) (lf 8255332435) (lf 8255332435))) (node (node (lf 111061010333835) (lf 5637472291) (lf 8560181064089500958776) (lf 111061010333835)) (node (lf 12148170901) (lf 837768490630152232) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571270) (lf 8855419050058031251528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 118756383326216) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147990677) (lf 131954482479188) (lf 8117477227315245695044) (lf 12147990677)) (node (lf 11658900736126696718364) (lf 119854821228584) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1135028616763637916) (lf 122608700391436) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326217) (lf 972885277557686284) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 8043618164838932889616) (lf 1044953868054364248) (lf 51131384569869)) (node (lf 57729259987013) (lf 864790092555223092) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738601) (lf 1044940128856637490) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473729) (lf 9932996628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 828760191998033970) (lf 1409392645)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1080966173204283450) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980596) (lf 747672308961034248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222795) (lf 981891932828155950) (lf 972878681830260792) (lf 11745222795)) (node (lf 135802102669491) (lf 100061195714600) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384969) (lf 1080976068808933452) (lf 14564384969) (lf 14564384969)) (node (lf 14093889000144529899582) (lf 81366679191564) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14429642887) (lf 7084252365015470014480) (lf 8560280149878373056580) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 9297978763947629002798) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 122605479100436) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 884748) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 8855337954478412857360) (lf 221199) (lf 221199)) (node (lf 110514274869385) (lf 1080962874132299828) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 1564732) (lf 8255283307) (lf 8255283307)) (node (lf 3244363) (lf 8560090982201348735014) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 918841536031588368) (lf 8560199075189475590194) (lf 10134560903)) (node (lf 131954281660560) (lf 918820091528314908) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 7896134310629814681664) (lf 133605361377491) (lf 133605361377491)) (node (lf 1112522164304265398) (lf 8117369107938839773192) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 134153572483132) (lf 1543675923)) (node (lf 66524279119913) (lf 981890277923356712) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191345281055680184474) (lf 1080983765390327898) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 990883183660941324) (lf 2105473) (lf 2105473))) (node (node (lf 14564139169) (lf 963849490866176016) (lf 127556905664586) (lf 14564139169)) (node (lf 46734412161093) (lf 927837188803641390) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 105014501015590) (lf 7047258181) (lf 7047258181)) (node (lf 3506473) (lf 8117315071340380995604) (lf 3506473) (lf 3506473))) (node (node (lf 1826959) (lf 1080943083460100112) (lf 1826959) (lf 1826959)) (node (lf 58829979623499) (lf 7527136373262611120182) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314408012) (lf 14966898758) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359067) (lf 7453367402570055188518) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 981891931620196380) (lf 882806686598266936) (lf 79791760605864921497911300)) (node (lf 837769598330101906) (lf 1080949680529866780) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48933972254741) (lf 1135012667536113728) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255266907) (lf 1044909887320457224) (lf 8255266907) (lf 8255266907))) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 990910671452045372) (lf 7748434236364146507923)) (node (lf 104466155454618) (lf 1080976068271767592) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820701) (lf 1004413776705437704) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 972878680487821324) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 810727103401459728) (lf 127557845188696) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 819754096281436212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 122608700391466) (lf 15638257863) (lf 15638257863)) (node (lf 3326259) (lf 8117396136133673811988) (lf 3326259) (lf 3326259))) (node (node (lf 352291) (lf 7379481341585722294300) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 100063611879478) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 15571083368) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 972868786225610790) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 945866977925742634) (lf 1204357)) (node (lf 57728185999399) (lf 819740899725983772) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960038027460) (lf 918836584202731578) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 9126903816) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797105876965343236) (lf 119859854393384) (lf 909828287046959160) (lf 9887797105876965343236)) (node (lf 16443187381) (lf 927840484519739432) (lf 16443187381) (lf 16443187381)) (node (lf 9076798001593970114710) (lf 927853679062138956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 16375676936) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 1080981571400237142) (lf 118760409858116) (lf 1237015)) (node (lf 516151) (lf 7084360467899201519662) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 122609640030220) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 134153572483084) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 7527136352371890192400) (lf 1099005867192025180) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 8855337974269622157364) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 105015708975160) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 1098997066267033620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 3506559) (lf 11945869362) (lf 1122437)) (node (lf 11142328850567594852366) (lf 8043645193033766928412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 7600959383852160712768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554908639412) (lf 1098969577670623240) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892968591) (lf 900818886352986164) (lf 1098999267706241080) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 864793387331960872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374922) (lf 113257751412814) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105567) (lf 882786895388639244) (lf 2105567) (lf 2105567))) (node (node (lf 14563860629) (lf 7895909104260166680592) (lf 1099005865581412420) (lf 14563860629)) (node (lf 17248559265) (lf 7379562416274619760686) (lf 17248559265) (lf 17248559265)) (node (lf 1925349) (lf 1004413777510744084) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 134154512121868) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 918813494458548240) (lf 1319063) (lf 1319063)) (node (lf 128107668906181) (lf 8855419039062914973748) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 127556167467068) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 7969822193439333613606) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 127555295051826) (lf 13355835527)) (node (lf 63225878470707) (lf 918820093944234012) (lf 63225878470707) (lf 63225878470707)) (node (lf 981902380672499858) (lf 9298086860234290741312) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 7231952413996934955016) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570224147) (lf 918841539252813888) (lf 13556596796) (lf 5570224147)) (node (lf 106115288719541) (lf 918844280247222312) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 122608834625599) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 344076) (lf 8658067521) (lf 8658067521))) (node (node (lf 972878685320429716) (lf 1134986279256391696) (lf 945866979670638666) (lf 972878685320429716)) (node (lf 97926681115941660810297348) (lf 95665565368366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 1004418176765280294) (lf 1908965) (lf 1908965)) (node (lf 3260715) (lf 9932455956) (lf 3260715) (lf 3260715))) (node (node (lf 4362346525) (lf 819740897712603164) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 864791192066850870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 122608834936902) (lf 7584211051) (lf 7584211051)) (node (lf 3318163) (lf 882796793678037030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499207) (lf 98960543219752) (lf 101162318004280) (lf 110510650499207)) (node (lf 1089973376620322962) (lf 819750793317302312) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12544200349672429617172) (lf 8043699260418551283784) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980599019) (lf 7453367386077380771848) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509573) (lf 1080976073842098252) (lf 120953527566396) (lf 46731190509573)) (node (lf 35738222026805) (lf 1080977167783411752) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556749) (lf 105012488142856) (lf 68725718556749) (lf 68725718556749)) (node (lf 3285391) (lf 134152767078412) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 9297969740255699828752) (lf 14764834908) (lf 12550627475)) (node (lf 113812943986823) (lf 7527109350565335220276) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 127556167467050) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 972858889278554132) (lf 3424567) (lf 3424567))) (node (node (lf 15302295684) (lf 783712105122873372) (lf 15302295684) (lf 15302295684)) (node (lf 8634058123378647646346) (lf 1080963974181027894) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 1999071) (lf 70926084186217) (lf 70926084186217)) (node (lf 3309929) (lf 1044926380263669798) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 884778) (lf 1597575)) (node (lf 1333122668064743462) (lf 7084387479601361141788) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120960038027460) (lf 9298077849736501100602) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 134149545492488) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 138546787147816) (lf 127555697705016) (lf 1140973575)) (node (lf 1499191) (lf 1080962874132037672) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 981896874993287244) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105000128732) (lf 972852293551194120) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 5838921751) (lf 119854821228611) (lf 16376168516) (lf 5838921751)) (node (lf 1564855) (lf 8855247898978539700270) (lf 1564855) (lf 1564855)) (node (lf 1585337443753328672) (lf 16376389644) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3457297) (lf 972888576092618764) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489084564) (lf 8043645186436697161744) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745161) (lf 8043699249423435006004) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 14966784056) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 1099005862360186900) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 119859854393379) (lf 8560172053591711318066) (lf 1613957)) (node (lf 1071961176664227982) (lf 7527172387765978988572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834460741651) (lf 900825486644019264) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147447) (lf 909801896485928968) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 981891933230809140) (lf 891820483057057852) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 1080966172666970152) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 117655797940308) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 1044916484389896204) (lf 2056415) (lf 2056415))) (node (node (lf 10805747849) (lf 783705503087001616) (lf 13288439878) (lf 10805747849)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 134154914824204) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 918813496874467344) (lf 1269911) (lf 1269911)) (node (lf 1044953874296258756) (lf 9298239976024551850036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930667) (lf 1004411581708681284) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539279) (lf 882796790993616934) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7305658333200028598407) (lf 878297595318222876) (lf 945853785531105330) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 963856087936303132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076883) (lf 105561170018368) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543862660726840) (lf 8117396129536604045320) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094675) (lf 1080971125838446656) (lf 14496235580) (lf 10403094675)) (node (lf 105565532897460) (lf 981894675969933352) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241869853) (lf 105012487602184) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 11945787404) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 783705505637187600) (lf 990902975944425546) (lf 1269787)) (node (lf 1026932878649893058) (lf 1080959576134516782) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 134153237741606) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 7453286327881157722132) (lf 3440943) (lf 3440943))) (node (node (lf 532513) (lf 918820090991149084) (lf 532513) (lf 532513)) (node (lf 129206509478091) (lf 8855337975369133785142) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119)) (node (lf 3473761) (lf 7969903258232626429990) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13490069641) (lf 105557613084712) (lf 107764488110136) (lf 13490069641)) (node (lf 33538661834773) (lf 918829986595848232) (lf 33538661834773) (lf 33538661834773)) (node (lf 12617969311018801217558) (lf 927851482454802504) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846315707) (lf 8117450172732132589576) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156114) (lf 963883583041880142) (lf 16375447612) (lf 10182981059645553156114)) (node (lf 68723570860085) (lf 119852807913512) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 12818137100) (lf 139103053766861) (lf 139103053766861)) (node (lf 3350935) (lf 115454224334860) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 7527091316375616405520) (lf 1998956) (lf 14698373275)) (node (lf 118211393151111) (lf 9297996781644673400884) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 1004403883919212594) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 1098986071150592020) (lf 3522875) (lf 3522875))) (node (node (lf 56628540203047) (lf 7379508363183486566428) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710789) (lf 7527136375461634375738) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 134154915668056) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244397) (lf 11945787434) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 134152767078442) (lf 286725)) (node (lf 127005338427527) (lf 810733702887145500) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625468997) (lf 9298023806540972556346) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 16376389740) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 112155286855720) (lf 882806689282687032) (lf 5033517067)) (node (lf 12416622771) (lf 95665565057064) (lf 12416622771) (lf 12416622771)) (node (lf 135804250415303) (lf 1135017065582329928) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 7969885227341442498568) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 119859854393428) (lf 111063828348996) (lf 12147925139)) (node (lf 68723570810909) (lf 117655797940264) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510666272924) (lf 122607894986764) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227913) (lf 16375054348) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 7379535378184181071888) (lf 134154512334930) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 7896071253637961613364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 14966734898) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375425) (lf 118757188632596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3416479) (lf 134155183292458) (lf 872488965)) (node (lf 10994736881380318601250) (lf 837755300651417628) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1504262753983479822) (lf 1135009369000935482) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104664576181) (lf 666607518889443336) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 927848737299611694) (lf 1098993770148020280) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 900819985864507432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 963882478497087564) (lf 8120901717) (lf 8120901717)) (node (lf 1007735) (lf 1044909887589253128) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 6641530507245635469328) (lf 8560262135479863541828) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 819750795330633774) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 14496235532) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 7600959357463881646096) (lf 270359) (lf 270359)) (node (lf 12101532535098123517960) (lf 9298086853637220974644) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131957033582792) (lf 107764957872188) (lf 131957033582792) (lf 131957033582792)) (node (lf 3457353) (lf 1044926379994726438) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 878301992559493136) (lf 8560181060790966075442) (lf 4764803079)) (node (lf 1581201) (lf 900805695434719260) (lf 1581201) (lf 1581201)) (node (lf 63228026183699) (lf 918839885153534016) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 7231925392399170682888) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 107214598209590) (lf 990899676335603772) (lf 9731956873)) (node (lf 66524279136297) (lf 927847081589604392) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 1135039055815114836) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 882796790993436684) (lf 1958111) (lf 1958111))) (node (node (lf 14564139157) (lf 900799095143464976) (lf 1099005865715630150) (lf 14564139157)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 860285396503117862) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375401) (lf 134155988697100) (lf 3375401) (lf 3375401))) (node (node (lf 1564823) (lf 963849493148254224) (lf 1564823) (lf 1564823)) (node (lf 1044953874296242312) (lf 8855274924974350483510) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016824881924623630630988) (lf 122608700719172) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424597) (lf 1044926379994873894) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133315338245) (lf 918841536836894748) (lf 8560280139982768406578) (lf 40133315338245)) (node (lf 102816485367955) (lf 963856090218020892) (lf 102816485367955) (lf 102816485367955)) (node (lf 46734814781461) (lf 981890279936835648) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 9127297032) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 918844288233209928) (lf 972892974139195452) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 112155823800360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 122604673794056) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 909828284765110284) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107127827) (lf 7084360451406527102992) (lf 14093746258) (lf 6107127827)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 12818284586) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 101165002326036) (lf 3227955) (lf 3227955))) (node (node (lf 1581217) (lf 1134992876326158364) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 918834387595395126) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 14765514844) (lf 16040943791) (lf 16040943791)) (node (lf 3195235) (lf 16375922726) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 13153894442) (lf 77978150488493595035746308)) (node (lf 126455515504774) (lf 7379517370382741323804) (lf 126455515504774) (lf 126455515504774)) (node (lf 12249052438445024641036) (lf 900822188109135930) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332403) (lf 74770817318920) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559947) (lf 5637693480) (lf 111063023042616) (lf 15944059559947)) (node (lf 16443154611) (lf 864790088797028392) (lf 16443154611) (lf 16443154611)) (node (lf 8191327264458147414166) (lf 1080973869785677896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227553884) (lf 120955406614536) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12147925125) (lf 13087211604) (lf 909834884116725828) (lf 12147925125)) (node (lf 1564735) (lf 131949449314344) (lf 1564735) (lf 1564735)) (node (lf 138553297830044) (lf 122608834625548) (lf 138553297830044) (lf 138553297830044)) (node (lf 3178765) (lf 990899676335603724) (lf 3178765) (lf 3178765))) (node (node (lf 85835946946058649289785356) (lf 837748703581650960) (lf 1099005866923589720) (lf 85835946946058649289785356)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 105015306715186) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 16375775252) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 101167015591986) (lf 4630618117)) (node (lf 25841409253391) (lf 7600923335263932383260) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 9298239979323086733370) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754100) (lf 91268592222216) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 1098997068682952760) (lf 13892706443)) (node (lf 135801968418983) (lf 1080963973643681832) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376776) (lf 1135019264605880396) (lf 14564376776) (lf 14564376776)) (node (lf 2105595) (lf 801722100888010764) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 7379400270195359711248) (lf 990899677409542212) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 7084387489496965791790) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942115) (lf 882810540257738772) (lf 942115) (lf 942115)) (node (lf 3473693) (lf 1998860) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 900799098364952592) (lf 188431) (lf 188431)) (node (lf 128107668906183) (lf 98964100251700) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742795) (lf 1826876) (lf 7315742795) (lf 7315742795)) (node (lf 3293515) (lf 828753594928267302) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 927848735286345744) (lf 115460666966066) (lf 11208302727)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 8043708263219759530048) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295513) (lf 8560090965708674318344) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422724115) (lf 918841538850160698) (lf 909835981346619452) (lf 3422724115)) (node (lf 66524816023593) (lf 1080969471201902632) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 1135026961187274842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 1044926379994693644) (lf 8658067577) (lf 8658067577))) (node (node (lf 14564139145) (lf 981863889644093456) (lf 13556875338) (lf 14564139145)) (node (lf 97926681115943860034904130) (lf 963865983540953134) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 1004410480183771174) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 747678909252026388) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 1134986279257047056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50032947060747) (lf 7600923349557583544374) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788191944845590604) (lf 1004418178912763974) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391835) (lf 107763280150566) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152082650513412) (lf 1080971123422527516) (lf 12348522552) (lf 9740205152082650513412)) (node (lf 1089973376620331187) (lf 9298239962830412316700) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 51132995510293) (lf 7600977402648716738632) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255266875) (lf 74774038937608) (lf 8255266875) (lf 8255266875))) (node (node (lf 1220629) (lf 112163272949836) (lf 1044953867785797692) (lf 1220629)) (node (lf 137451705688242) (lf 112158239719464) (lf 137451705688242) (lf 137451705688242)) (node (lf 8389369933) (lf 14966390792) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 990893079265738764) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 8043591143241168617488) (lf 14496399448) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1826858) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 8560117993903508357140) (lf 3375413) (lf 3375413))) (node (node (lf 417827) (lf 7527055294175667142684) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 1135007169977679926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 1826924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 1098997067474993190) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 14093533226) (lf 1597573)) (node (lf 57727112241161) (lf 8855256896282189807644) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027460) (lf 7896125300132025040954) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 990866690986311688) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474035109892) (lf 8053391395) (lf 115461069619256) (lf 9887797112474035109892)) (node (lf 134702591025301) (lf 98961684070440) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 7896134317226884448332) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975708) (lf 8117513223126915891208) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691175955) (lf 117660831383638) (lf 120959433146436) (lf 3691175955)) (node (lf 516143) (lf 7379508373079091216430) (lf 516143) (lf 516143)) (node (lf 6241853473) (lf 118760074313740) (lf 6241853473) (lf 6241853473)) (node (lf 3375377) (lf 13288128524) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 7600923328666862616592) (lf 134155183423580) (lf 121506572230805)) (node (lf 57730333745221) (lf 900818889574252596) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 122607895019576) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 8560280123490093989908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 134152364458034) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 8855301932278463594524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 900825484228100160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 828737101985300488) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 918841538447507508) (lf 1044936275868319800) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 900822184887795752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765561280206010400794) (lf 963883578008715342) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105535) (lf 909808493555515404) (lf 2105535) (lf 2105535))) (node (node (lf 12416376969) (lf 8855139796094808195088) (lf 134153572810820) (lf 12416376969)) (node (lf 1153027620231119008) (lf 7527136368864564609070) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 14966489108) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 990910671452045324) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 7896125277042280857616) (lf 1319055) (lf 1319055)) (node (lf 119310502109321) (lf 981883682867068980) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 12818677820) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 8560118003799113007142) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 85764591607836) (lf 11946262578) (lf 11208417415)) (node (lf 63225878437907) (lf 9298077833243826683932) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089988771729391762) (lf 963875879145603136) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259417176) (lf 7305739390291907379208) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3422773267) (lf 927848738507571264) (lf 972888576092618812) (lf 3422773267)) (node (lf 12416639157) (lf 927851479636181032) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 122604673400840) (lf 6241869909) (lf 6241869909)) (node (lf 8658034801) (lf 16374906892) (lf 8658034801) (lf 8658034801))) (node (node (lf 972878684649324680) (lf 6641611572038928285712) (lf 8117540281008563880010) (lf 972878684649324680)) (node (lf 97926681115943859833552900) (lf 1135002771931168814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1004421475300212774) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 972858889278406676) (lf 3309867) (lf 3309867))) (node (node (lf 270365) (lf 837755296490520604) (lf 270365) (lf 270365)) (node (lf 99740291233316286277107722) (lf 9298023804341949300790) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 134155385487430) (lf 7584211047) (lf 7584211047)) (node (lf 3375457) (lf 1098986072358551590) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004103) (lf 100059182333987) (lf 134152767111224) (lf 13490004103)) (node (lf 1482805) (lf 837765192095219752) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8855355999663247949896) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 107761266884616) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 112163273244748) (lf 134155183292476) (lf 46732801187861)) (node (lf 35738222026781) (lf 113257751363624) (lf 35738222026781) (lf 35738222026781)) (node (lf 51132995575837) (lf 134155384979464) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293443) (lf 107756703416332) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 6863008529720864587792) (lf 16376365148) (lf 14698111123)) (node (lf 127008023060679) (lf 837768492375031860) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 12818677802) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 1044916484390223892) (lf 3473719) (lf 3473719))) (node (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298239977124063477814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 122609640243282) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342697) (lf 1099005863568146470) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1998890) (lf 1204363)) (node (lf 1333122667058085896) (lf 7379535384781250838556) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14765629636) (lf 927843783457488954) (lf 14765629636) (lf 14765629636)) (node (lf 16846315731) (lf 6567707497755597504520) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 138551552344104) (lf 12348915768) (lf 3154255887)) (node (lf 31339772796967) (lf 98964099989544) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 1080976068271833164) (lf 5973401673) (lf 5973401673)) (node (lf 140754468896988) (lf 1098997065461727240) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1237139) (lf 1135026965952036954) (lf 8117513256112264724548) (lf 1237139)) (node (lf 1564847) (lf 810743598491795502) (lf 1564847) (lf 1564847)) (node (lf 193522637176864) (lf 860278798225293332) (lf 193522637176864) (lf 193522637176864)) (node (lf 3490065) (lf 990902974870536204) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084564) (lf 8855301925681393827856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101532535098123534404) (lf 8855355988668131672116) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1080992019110461640) (lf 1004418177973239864) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 134150351585300) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 882803390747803698) (lf 1105927)) (node (lf 1581231) (lf 900805693018800156) (lf 1581231) (lf 1581231)) (node (lf 63228026200147) (lf 9298059838636526469184) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896951) (lf 9127149576) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 1080971125033140276) (lf 909834881834975292) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 102262634922024) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139091) (lf 1135024762163740756) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 81371108376588) (lf 2056383) (lf 2056383))) (node (node (lf 12416458901) (lf 810727101253877776) (lf 16376184902) (lf 12416458901)) (node (lf 614467) (lf 900815588623450158) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1044940126843371540) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1044956066809085964) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 963849490866536464) (lf 1269903) (lf 1269903)) (node (lf 972888033719779464) (lf 1135006070466347060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722712141) (lf 1004413780731969604) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162451) (lf 11140562982) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 878300893853155356) (lf 1098993769745367090) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 981870486714220572) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369477) (lf 1135012667535818816) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 8560117987306438590472) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 105561169854499) (lf 14764703804) (lf 12013707411)) (node (lf 1531963) (lf 1080973869248479272) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 860285394489851912) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 945853783786012684) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 8043564121643404345360) (lf 1099005865984065610) (lf 1946378259)) (node (lf 918844288368394372) (lf 1135002771931463726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986815079) (lf 134155385225254) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 801722104780570644) (lf 3457327) (lf 3457327))) (node (node (lf 1319069) (lf 85767544438812) (lf 1319069) (lf 1319069)) (node (lf 113813212455051) (lf 900819989085880374) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 122609103372362) (lf 16175194347) (lf 16175194347)) (node (lf 3490145) (lf 909818391442309158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900799099506311300) (lf 107215269134376) (lf 7748515317645549535288) (lf 900799099506311300)) (node (lf 33538930286613) (lf 927837185984806952) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 963880277192114248) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846250203) (lf 8560172030501967134728) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645083369476) (lf 981897981551394894) (lf 7453376426261984362564) (lf 10182981059645083369476)) (node (lf 68723570860061) (lf 131948912214056) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733389981) (lf 14965620748) (lf 121510733389981) (lf 121510733389981)) (node (lf 3482023) (lf 118753161871372) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 8043600150440423374864) (lf 8117540285406610391122) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 7379562419573154644020) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 122607492366386) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244349) (lf 108861583835156) (lf 3244349) (lf 3244349))) (node (node (lf 88859811084653856798556166) (lf 7527082315773431414812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 7600923351756606799930) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 134155385634904) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3309933) (lf 101159096746026) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p33036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39aa960c3fd08163c8a95fcf7d2256118489152bd9f3244c42339182a5770cec01880ff24c20d5222bc62308ad4ae60b7819aa56f1b8c34c52b58a26191c1bb84929ea33d447f484671fad4ace6a18df908ce372a77ecf7921d6119c866445781d6115a759cefd1d66119c77b52b18dc21474906832c9e9b058c21d84b69d9b3d3476681871f894abe29f801d04210bc618d82f0a55b06cc0de81508eb316c4040853104521fb43c2875886cb104c1b252ab837607240a852a9807a0d92953c0e108b14a9694d929ea54705e417952a18d661a6a94fc04f04214a76288851308a54a6e2bb85730d9509760f7825ca533077c0a8529794c6309417b8c5ca52b0d240708456a527119c87452918cf20bc2947cc4714aa0bdc60d528d8b6207b48fc52038dc6480a945c6e5066d4a261a48456a50f1584023859900de1fd4385c7d50e154a1609182b6a50715bc10652818632079c19b51d1813e0c542ed86dd243217f43add1d10eb5159604f82368543159430582a10a62080437e87ec85e70c6c179527f863619e41794f4182e2068278fc6cf0d2117ae2f585e70a8d0d4619d83509e2707b4040822a9e1f3c3c893839522053c3e1cd838f22853c267848f131e1e0ff47a04f139e123c7c1fd8f129e430e6c2a683549e3f1004784cf211e3e101c784527d8fe21c3a93dc6d10d2149e60928490a38b0cfc2da91c524e144be20183ff225d49de017926ea4eb06cc0de8152a4e70c6c30a861905dd49c60f68087045549be2a78356a4db102c2a785b1067607b4040802f04561d3c1ab479b8faa1e6a935c1b3037a0562934c55b24cf00f40fa52658ab218b2394c7d50e51498e30186010d9549863ce872b8f0a1caa92fc6bb0d5e1554302525d880e102470d46858a7614f434251ab8af246aa3a9c0f70325081e35f86bb040e08f23a0c4a70a391c76372869a8c7f076c36e85db062e027c16f87d70fba20b440587350eb620ac38e880924b608dc06080c30bf617f42b180450102009c2d8854b04561d5c3a987d510221bdc3f48741001e14c410081170c7e06c4356815d0cc60bca92dc5db062e027c11a52598daa0caa92bc6dd0a3d495614c924aa4a70d1428a8513070d494611e8089016a0fca927c08704511d9640f8764a49b0a4c925c03903e949260f2924781560322922d17d02b7153c88e415782ae06d40ad524381d6116a152c315054901ae015835300d649063828796a4130c44904523f80560d4a91ec34500aa02d41c34ffd83da07bc7fe523ba22a102c7935239905a1d6a91bc1b9246b072c06452338a3e0644918c7d90e5b209c396522f83ce48b60928158a4571b742ec84290bfa47443da52298cea19cc2a352278b6e17ba883d14f22364874883514fa29e0ffc1fe8f2ca29f453c2058f1aa44b15442d05223835a0302910c6770a021a6a90fc1630975487620283fd1e15486e2ed85fca433176c0fc82368867145405a8432a42f39dc749840b1c29485690a911b08123cb290ac407081a3c2a909cf2922ea102c88b521183ba4824907c51f241b1e3c3efc7e10fbd482e18a82c32413077419752078246079c16c8158a40b0c6c34092038bbe1b2a900c62301d609c20d2c6130c61068e0d181b3034947e629891f90b9d47fe06781009043159c024836e8e0b208438251fd808e01ba8fdc6790d9547e63fc881f0fc947de2d885caa3eb077c0aa51f386a647c62e791eb8f321ff640887fc8e9f47ac3a751ef88163bb28f6c64b025e0ad23d4c7a923d7207c3ca51e98032004c03f51e7827a04c40e751e58c421a0c13951e38c9604bc24851e183ae06c428e8735105a1f5a393c8030e4d477e33b84ce8ba3015c10845cd8ba214942e651dd827e04cc0e751db8b5e10042e751d986860ed41b151d78d020bba06dc0dd01b6073a219c5ed08651a7e28a85ed086d0d7e1a1835e8d3b1a74357869ea3530a448d451d582460b5c0a847a38a2a10ca3a2c5550ab244d237ec6fd0e891d0e3a187d50f4547068e0874ea3a71ab42fe882b23a320b440251cf903e1ea28e6c34306c91e7e2ac81f48ddb1bb43cf51cb8686156c1b247af86861eba3f8c81f0e9d1eae00f8112800f1e843d54003800e000c2d882288ef304940e747698dfa1de2378c6f10fe11bd637a8768a393009c0158f0a8f431bc43d051c786860d8a8e2c3d50df31be43ab51c38b9e1ea48e0c81f0ff11ebe2ab83648ea3037c08946f98df21eba39fc73f10421d428dfc6d70cb51cf640f873c8ecf1d9c8dec8110ea546ee0708112a37303148dbc7dd236b202c38e51b3825204b401141278256049c01151b18242047c01151af8cee05cc26751ad813e030a8d5c05b04211c0628883db08650cb6188832c8dff176c36e809f03b6147c3eb87dd0e021bfc3e6871d101212ec06084050bf50a26144863581be09c2317c6350a6e18ba558d1ab05960af41648ab0a35746ac5ea82bf15a146ae16082cd154926fe4e184a1137d46a606f91a78c3209c284ac1df02460562843c16f02e60fd283dd087212a102c83d5087880a0ffc84350bf881642fa8d2d0e5214209e482c51a3836e06fc0d050f588c6429a780cf011e0a102487a4f018816101c7804e87871a0e6c1cb8e86a3431adc35782f2a33f10ec478519d8d6e1abc0b882f0a337466c79d84092311466e20584071e6d) (ReplayFast.packedGroup 6 0x190408e8480a6f7199c27986d326f31f644018690a6ef048c15a53438bb24d0a9bac0a108520e542fe537387ee1062397c1950e5e03029b8c16b09754dbe0828022a6db06dc0e28152a6d715bc9b4c04f041d488e9118194a6cf15bc10753658daa0cb29b1c17309a14d860df80c8a6bf058c273866509754d7699e9346a6b70f6c268534b83ae4d2a928d251268d4d661ef808ca6af0f6c21945ff8d82124a2fcc5ff0d4a17e29aac6df06594d4e38f878ea6a313a45d7534f8dc20cb29a6c03503e94d2e938923103294d263ef8760a68f1b84907832ca68b055c09182dca687028421353418aa2169299fc8090bf94cf62768baea6770654918851e901f1e4440753398dd61e5299bc03526294cd69958520a6674b2403f533182c6199496b532f8bb217f2996c51f26571f7c40653298f6a1c5a993c5dd046d4c962b7929ea647030c990d2770bf91cbe8da872ea63f199425c531d838a056298dd271263346dc061531780724c562aa81f4a5bf107c20c83db0a114b763f487d6a59705cc5db52c9809601340e752878dee1ce2942c0ef02a146e68dc9270836306c43f652778e42203a937c5e3086949662aa83c6a4a313ac5d7524f8bc6181291fc371092548ce05080c2a42b1b4c279851ca42703ac3118272a423004400d81128c7f0c6c31f475983da1d628f9c33b23e51bfe26c86fea41718ec96e5203894e4b228e2c31d25090a860f582a0a35b0e54943512f83ae48ca035c33b00d53c861a39250906f129c96547418db21d0241ac311242120ce90a92129063144496f482d880a44ba413c40b24ed20960158f20903f19d49014817810e47121b2c34706c9159618b856485df0c7c177481186224962405c33b24dd1f8619d923e8fab16d492747d38dc2482a12cc1ef04b10cbe188832e846b0c5c11a422783da089a115c1ed045508a60f6822887b30cfc1ec479383b246b21b7c33d06dd0a9e18a82a6840307ac10041ff83d607fa11bc317046d08ce18b823287ab0cfc1ea42a3862a0a8a12fc1ef04bd096e0f7825a86570c44195432986220ca2193c311064d0d4e19d8352869f0cec1a7435786760d5a224c34108910db619e836c8e6f1e4c39b47918f261e423bec7930ef91d8e3c987628e431e4c39041b18fc206c2398c7e10e611eee3f087ba8f0b1f843e9471f8fc21c7a007c785001d1e0e3c287828e2b1e1438a470d8f0a1c323b6c7850ed91bde3ea86f68e271f5438947c18faa1f02404c80b10111ee640587b88f4f202c3d3475f90161d7a3a5c80b0e951f1e40b87c68ee3205c3b847cb902e1f2a3d2c8170f49200e41388248f9f209c3e747c5904e1f123d9c8270f651fa641687e88df720b437d47cd905a1f323dac82d0f691dee416877a8ee720b43b9478190061e023d6c8110f591dfe408877e8e23204438847e5903e1f92375c81f0dd51efe40f87be8d5b20cc356482f906e1ab2415c82f0d591fb641a86ac8fd720c435647e990561ab2298c7e90a611f9e3f385308fcb1f94298473b8fda14c239cc7eb0a6106c639c81b08e6f1cec0d847358e6e06c237dc7350361003e37d800e8def1bdc00746f38de6003a377c6ef001d1bae375800ea627075c28f87d9104e2094988c6670d214c3e20f83f4a61b00ec8e642e986260ba2172c31305c90b9e18982e687af0cfc1eb444b8682112a974c1dd25d14b4e18d92d286c70d0c1b151df8a22477a945c31925154a8635d92a0a5530d0c95452798a2649e2948c31b25214a9e1a492a6a6170b6c940527183b6495a904c6e12411081e2da9270816302c410352438c46490a410c33d10414c262a991d8a3af0c6c8eb51af8a0246ba3a2c55b0e8908f618f823c886f145421b436186860d82265c51109950d761a1835c87ef0d1c1fb43f1868e0fc21f7c34707dd10c628a8430885f145421744358a2a10d2159c31d05650ade18e82b685730c7415c44538692114a983c31b05dd0bb618d82ec88b70d2422d4455869211521c2c3450709125628984948927144c24944918a261242158c31d05610ad618e82b4870f0d141c34383868a0e0a1bfc34506fd0e061a2838087e70d1c1f943f5868e0fd222cc34908b11236289848c891f144c247433786320cda269c51109a5133e28884ce899b144426644d18a221342843c347210d4bc61a292f0a5c712b4971529d86924a7292ac55924a9478e28991e2a3db0c748f6530580761eba981c09901914c060188354a5ff49841aa52fd81a24aea97dc5510b4214f43164749902e1d223bac8170ee94be6105820d002214cc0fa52f782e2066a97ac0cf25754bce02992ed041d4bc602d8579070d4bbe33c867304e94bb605880ad00450d5619d8354a5d714fc00e820ea5d31b8428e51a182f24682973c2f725c9115e1a48456a5cb13b495852e3824a4ad2970c1d505ee05840c952df82f602940e752dd8db24b6421d87cd0f9e20b441387d70f921d040d3847ea5b71b6425384ed1c4a1cce0eb87e303261e4c39952b183ba4ac296cc16b0ce24b5e21d84b8a5ab07940a852d38cf20bba1b1c03706c54b4628984aea59f15bc2d245df8bc2177c2a352cd863a048c15852cb83ae13b4964c6d90e824b1e32b92c58fb6205640b88149c4b075c276851c9c433884712818b031a3822712ce25030e385a961c56f0b4138867108e0f0312)) (q (ReplayFast.packedGroup 6 0x1b4c26d851ea8171b84a03540983b6488aa03c1db0a4150162798b02a807049c01182630569500631e82a69d77062c0c68ebaa65f164499753ff825e12529fec63b0cb545760b6819aa21b3c24416910d08164572072c0e901ca073a9fdd1591e760ffc89453f98b260e929fbc4ef09e21364535519ba33644929fac4ef09e213a453253f385b60542270c66509c249ea9f8c31b02e2073a40bc0b30bc6205a9f7c17105e54fb60b983e109a14fae2f680b508694d660579358a69f07749a753718ce24dc29c7c4fd271d4fa60b89290a7cf186431853cf82c6138c3a945a98fd24f3a2d3c5a70a6616a29ddc6d103b613ac9dd539981264e629f2c1d30dba13b49dd539983a64e649f1d1b701814f860228200a793075c9cc53bd89e613bc52a51e58d72479415a53b7884e4ebe3dc87dca74b0ac43228272a74304bc249539b824a124a9bcd3790a394d6e050809f16994d461a4834709994cf61f1817b09a14b2e1ed92caa62705dc0e75303a652030a965c6af0d6613440df87a2a50f199c3328c2aa47f07dc2b251a3808a158c9434bbf89e64c4a5ddc125247d2ede12782b4975f06fc2684ba58de21f9a5d0c7290ead2e5e0b282e4971b02540afc7150f3903c6078815e96f71bc43cb4b1f86364eba54fc0332592008a503c03706bd25ce0be82f2918319dc9ad426b8246055203ac26b140e078446082470482092c5c68b1f153e2eec5bd8b9703ba25cc26a92cb034606845d0803302da05bc20f80230d3a155c03a91c6972f2efc135824b17762a7c1208b1f048e2e3450381e103ba4e944b94b7b84d6092c5dd8a9f04822c7c1238b8d140e078406491a309aa07744b94b6d8a6a15043184a07940e09ac0eb82470482092c5c68b1f153e2eec99e89738bb61b84135851f106a1f5c3ee92391012486c0f28593042a2e5c11b807d2605205e1ba84348dff1544318426b92e64e6c5c681d904d6205c3708baf17421bfc5dd86e304864edc9108a9f163e147c41a8bb7013e1f5c3ee82bb05861ed48da8b6d27661e4c0918ba500be01a42f19299172e1814085859d03e91bfe4b9826b102e2ebc5d093a126a21bfc5bd81df1e811bfe4b9826b102e2ebc5d093a10dfe2edc9d1c17317654e8626a8501176e1bfc9e58b7a8dff49c43eb87cd0ce205ac9c186ff09762e949ef8b1e975f140c34e841f0836155c1e48baf0c6219cc30c86170d361ad4371919d235e2eec5bd8bb70ce205ac26b84bb24e249463e787d8902f2efc40b897327362e340ec826b24a20be45bd817103be06849d08504902f4e8c5dd8243163e2a7c9cd8b8d12e60764135925105f22dec0b888171767077c0d0481787f225cc04f939b171a1b540ec826b09aa13fc28f8835176e2ebc3eb87dd05760b0c33292390f9a46d45b6879303be048c02f8069042605645cb8565046612b42ee8817176610ec25a53a38be24e6c5c686d512e6076413593bd24a20c7c17c8a9f16f605c417986b90d7a1a0c5db84db106a0aec1618b6d03be048c0e78239056d4e6e11f8b1f153e09245dd826b12e64e6c5df81db0dba4e5c93884d5277d4e6e124823f277a09aa9cac7310f1d488e05080c084d709ac9118ba0a6bb1564318522392e6281c04993e1171a074c370922309e22eec9d1851e84d74f8c5df93e1171a25cc50381d311821b849ae82f716f619e49ca82ef04862eec54f927f24d206cc0de817d02f2106420f8bb7079213549388835175e1f5c15d82c30f9a2db47a6939b176609ac9e45395a7c62efc9f08b8d140e25cc0e9935d05ee2dec33c86e107f22c7c04f93e517761b8c9ca869b153e147c41a84fd0fae1f745db92390f9a46d40b187930426159411986a90bba205c25d53e58be209329f1d3e1171a281c4b981d326ca1e3c3ef9398a7c3281c124823f17762a7c58f93e1177e1b944b981d30dba4e5c9ca9270a7c325cc11f8b1f153e09245dd8a0703a61b449cb9398a7bf0f2421953dd80be0f029edc125092909ae101826b00454f660278022a7af15542d253d582da05bc01152cb89aa136496553d382e606829e8c61725291ede3e787b6a79f20142fd53cd8b2601a499153cb82e249fa9e4c64b056d4f1e2ab8630a78b05ac33886fea7871ac435c869aa7831c5440053bf8346495434e53bd977625cc58f824d0dba076c0f193a5153e4eee9cb9270a77319e434d53b789de13645df8bb70dc648829dac6430d954ece1e593b18bba109a9d7c67d05e2187630e86caa75b177411a53ab8f1e1f7c29053a9805e025a340c68105e54e9626a84db25974b2c0d05365860a4d929d1c7dd04864e8a911c4f10126074c36e927123721f643ee805f0e5a46d491180c1035a44bc07793a5171a4dfc41a82f7177e0aec5bd93a7a55a49fa9d2c1d3012613c493887dd236a030404f823f163d4e8e58f91b5273d4dee17f937aa7431a0c179539f813e03029cec6c104794e6e01a803902a14e6627986d30a3d4e5e3ee8809236a1f5c91c809f0bb6486c2b2821701854dfe182937ea72b135426e869b0cee2eda9c9c557238d1de62898778a723200c3c447a78f4e1f729b7c10b26dd4e3e33b817326b54e360ee9346a7174cd42fd47fb8de21fea9c4d1b70a414e1e91c8716a70b07140a853838ce20f2c25d5381814610a29bfc1d509e64d1a0c9c68309a5057e0af8192a6fb) (ReplayFast.packedGroup 6 0x34dc6f785af010635bc677840b039a37b42a585111ba237563ce87990e2a1ff404b85cf030254226d7c2e129a1361e92a8de09adf07346f78ded1bb200e42ad91cd07f2152c35e86b50a22020c2d78d6f0b9e1ffc38980970302142493482990d3135be01c855b239a0fe428886870a1206046d78df5053218cc30c8d6f28e6361a0e6c027005e0734677d2551b9507360128cef0ab60d0ca7386c70d7a073435a81c30d861444a8a925503ea0a3434c8625011a16ec284854702124f642bd4d5b9baa4bc46ad53898d32043428451db8736519a6ffc63d0fd137761a98ddb87360e341cb8dcd19de36fc6f24dd19bc237b41ff8dd106a637fc6e9c38925a137461ff839706a534ce0ee86e1065e48349744d2182be0d4a223c6eb088e1f92221c5130a2a158c2b08d2125e234ca201c4031be90dae221836b0dd536fe28985152a0136f605081db1ab34e240614d578a2614542b185611a9e4bc46de4d418a2614546ab92f11ba134f628985151abe4bc46eb4d3981be09ca69ac5130a2a158c2b08d5925e2374a201cded1a6a34e46f48d3d29c61af420b84031bc6118ca6444038806538c35e81bb038614446e184b3299213b40d08a509a7b538c6ed8ddd1b7e118c20486bd0d6a144420e8c9d09b61a6c6514d3988364c1269ad4e31a7a34d469c8d410a9616bca3d91cf0ff2476c3468d2caa37186406f829104e55466a25815f10150126024856706d91eb637987ad296d545e962865e8e6b1f2c39a525380a2494aa32d4650e755456289851500a20eb41c0551387fe0d5aa59d4b30f3954462888a6509ba330aa87c6bd0d6a1a6aa86c61904e5542e01680d10682119ca7d8826aa131a1c28455078a26144468755058c3218ca9d6c0a32759540e0dd81c3034154061d894dea9ff075ca7ed4f10a3d53ee93080faa9f31b1c35a8604a9ef1c4438354f58dbe17640ec933fa67e0cbaa79c6dd24e253c699585fca9df1c4437954ed8dbe0ca299fd33f0f194e469c88690a9d71e7438691fca9d3144c28880cb01a2033c68a8d030c46116aa73c5130a225382a72c4671a3a3454a71c6172539538607084549a1f0d249214cfb9a1e4bc467d54df80a20e02a6eca6529b7136c52f49738d0625caa6cc5af290b153ca4254d789d61d04a6ad2c50cb547ee37191fa96f72dec2cb54d3872e153432a82150b314d860d9936083ff01240ff547b8106100ca3d54d184be1d9ca2354cf8a5a112a3e0c56d07051dae3e0876aa99b1b0430254c988721354a6454cb8cee132aa64c4cb0966100c64e40958106101404a54c78a0a05cc28754c58a0a143ca61c17309a552de04185af296d53062b08395008e0db21eac5af07a952fe1548210a97b19e434c54bb8ac64f82a5cc561072a1662a5bc40507a952d61548270a9671cac07f54b1824a123aa57c40b06a552b635c86b1295718a434c54a981160bca9ffc64b27fd529e1bf838700a20f1a8e1c0830b5e10148e183d4a94b05e417653e785224f9aa51c4bd254d5286370851ea93f0364308844aa93b0ff42d785cea937033c07c5499801a097aa4bc79110391db612f876d0e75525636d832ea92714d42a0862aa9230c6c18e8319291f28445e682f717851bf637e879ca91b0bfc600548986360c74a44548b850e50caa44c619051e09baa43c53d0a6e1692a42c35723d6172aa41c2ff178152062d885cf05fe081aa3fc48106ce10d2a3ec31f06320932a3dc4b307ad51e61e291c6a8ef001c1ea5475863e0c6491b8605049951cea2494378eae1c4ca254a0ba86e1b2435b8605141650bca38c31f063248dc126546f8c2e4a22a36c0d101fd51ae1708d6aa8cf08640159466a8d300ac1a994678f3a5196386806ea8c70a640a8546185862fb2a2fc4bd08a551762a0862ca8b70c7418c82dca8b3020404a470b8e1601baa2bc0470e0601ba5d2cba50b3151562d887e4a86f50dc50554538a760fcaa28c2f72719513e3d086eea86f0c7418f9282a6130eb41b14d5d8aa64c326a6c051070916d604385b507ad352e17b8305184d351e30b862a9a8b0ed468fc55306b933e6075862304e90d861dc803706c1286e01d93089417513c68f8cf9286e06e40e08d4d033635140c38a1b1416352c14a8d5c94373534a1b831b063228741708d47051e3572505cd4d286e1afc18d86b714160b0c4eb82e105f2351ca2889e694173534a1b86bf06361adc18e8a0b05c20be46a38a1b28a30a3c34c544fa86e0a646ae544d8c3209ba5bec2f716f9512e0408096a8930b84a23c5b11e2551164fd89f905f22822a21c3950ac2011c1b754418ada0e12a1fc55728730edc1b15437a8720c6c18e94331a8e3574a1b8b611a9a0b846a2543d8772154c1b1543b8c2e4a9aa1cd439063a0c6403a82dd1a960b141638a8ea8733574a1bd4331a8e0c7418c92551a3e09ec16e8d4aa86b00d43cf543386360c74137826d0a6e50c600a81f4a85f0c7418f942d809e082aa15c5db0bf550a618986670fd1509e0db81bf03355096a128b7f05f22dcaa12c2fd06062feaa11c791105d50864fe8b9905fe2dcaa0fc45109291876310861ca83b18f412882c105454ec605193b0a83704940a95419811210629dbc1db01424edc290541782fa1a0c26753798da64de2a0ac0a5014e008aa09c07900e6008aa08d353065d503e32482b8a81b))) (q (q (ReplayFast.packedGroup 6 0x15a42b586caa5531864145863086c3154c1b0529f894e535a152c63d05494a7628f93af0851167e29f85390b3d113633d844c870301641c05267837a06d40ce444d82e6113427f84cea4c316dc1fb52538ae20e0a921c055039d47f60508424a373490c8dc91fd072a44628dcd1b91ced490e92191b91ce5490e8fe9100a3ff44fc1c6917aa3fb0e6c1c7913aa3733a441c68e849bbb129454b4ddb838607046eac61d04e5373e28a80ab039d371e26e851c9aab12846aa4dc38bb202843c7878d0e3e1eec4049375018536fe2f285469b73027c9f19270906b1b8441a4d9f814217642144d9b811613141fa483183ca20c4a098511262536160f183369ae31764a794cff88c211b467f8dca832b058c0ca4d6d89324b64928851a9abf076ca06419583ae06526aac6d927f92bee2ad92a8808301046f294e31bc615f429184790a2637646a094f919762bec2c88cbc88931efc2244d53851609c269ec2d902a9341e2508afa99ff538c6e142a98afa0ef2020c57d1bb203bc154857d1bb2350467f80411bb2343407781bb038636a40cd818713bd33fe02094e31aa61af40dd81c30afa376492a8cff1b8603446aa8ce90432366c14a8d5f033634346c182f11b52061c13e8d6d05c227e267fd255055350fc69e4041855233fc68380409ad349840804d078432148c1c6854d0afa37646a0803101a20d543ce872b1a0e3614a1a8e0104ee35fc6b88d02808333fc1548523071a153419e857d1bb2350401880d11ad20d543ca879d0e561c546c28e01008136166738cd704fe35c26b4c02b0a460e342a68d411b09341e068827b257533fe2be8d071bb200c4291838d0a9a35041aa879d0e2a1cac3ca82a91aa60cf46af80418eca010467f8d7f1b7235a43088d6e99ff03440188d9f0c2209f412f810105c2061c67f4d9f8062340c6c88d63030e102ca254d078552148c1c6854d0d7a070c2be8d07039a00b46a080d106aa1e7439585591b2e061c080827704fa07d46be80150c320bcc1394d85a9d60d526b8c18702010aa6291838d0a9a538c6a9857d1a2a07340168d4106aa1e543f88d851b3e538c14a82a91b1237dc6d894491ae136162be81cd005a148c1c6854d1a820d543ce870d0e5636fc10c8d849b7f00b48fe8d8599e250d470082771b6236240c391fe8abf15642af4d5f85160aa635e81c30c320aa46a7c2f304dd352625994cf28f535066a08d4f01de144c2888d852566357c22a929d002a006c29e85371a9207d26c2c0ef0392144c36185112566357c1a49243253a4aac15a853d253d353e6a794e31bc5353e6a080ef0376070c23380d11a9e372c2ac8d5523720a546ad81f50a7a18646d48011041e360c13e8d0d0336090c03a818713a616445024d5b8ab2355e14a86309aab3804a1a8da91b0609dc3088d6d1a1a36bc6e34d418ab63504a1c80ef1bea07240dd8cfb02a935066fa80ef1a7b33ec9554cdb805247f266ac6990a11334e00f83f68e6b156c01e94788abf0a540fa452b8ab600f46ea45239b9a144c28a92f11aa51206068846101fd112e233951288870a54a1a40418aba158c2b0804119b6494c6ee40418082125c02f81c903764f64077815280e30aa4138801b297d01062b085631a7a15842b18d411b7e051c2218d851aae0e6c0158cd504ee334c2af85230a5614a4a71862f1aaa1a1c23380d106aa1e543ce87990f7e1cac38687fd0892112c07d8163008216042e48d5a808301c403781d30086010439a84809b7f15f46ec805f2371361666a8d5184ee49a26a4c2d7042133ee14a926899ab158466a8d570ac633ec6a092d10752377266ac5610ac64f6466a84671b9e34f266ad3d90ac2158c29185130a2a376c66a92f125ea3524a8392fd1aa933569ec80310a4636fc2b085631a7a376c1aa87950eca14ac2ae8d5119aa4bd46c28619051609c400d821099ab0a741548d85019e0972669c5130a2a33549788cd299f715842b18d3d0ac2158c67d8dcfa9c6355267dcdcf19f6155c9334dcf852a36fa67dcd57072e33ec291857d25fa376267dc5610ac634f42b085630afa538c6aa846119f536fe2b085630afa36fc67dc1cd19f536fe0e481bb1b7e03bc0aa4d558a2614546aa92f11b9d4f662be8dd89b7f15f46ec8dbf237303bc9554dbf9b7e15842b18d3d1c031564147934c9bbb15846e64dbf9bba072436182b50ac2158c2ae92ab1b7e4a7c6a84ddd8afa33ae0778dd899b7144c28a8ceb25e2336a67dc5130a2a33ea6ecc1cd1a2537561d491c69ba3076c8dc4d6f83da152ca2a4cef81be0a34139853703e91db606c86110ed914c60c68096839b34dc6f68def039a375467785309a6b0bcca8d4cef9b8233bc205802f0a9637742d88081081600bc6b745318a6233be92a8d788a6337546778ded29ce37442d8854b067600bc2058d350a62181c6ec8df908c618449368d9305be037c14682729bb3156414c950f0c6537466f685630ac2495469e4531881600bc19d85b103da14c43f291f90e221e54a2584f9104d34d60f680391bda144428a8d351c02156414c950f0c66181c2a0853107ee1c4400f8dd09bab4954a73926904ee0a346bc8df91b76364c30880d91b5d3746a2581810225356e28985150ac615846ad4d878ab650e20afc35702be025a6b7c5111ba9100e1cd87e0839b34dc92a8d870806) (ReplayFast.packedGroup 6 0x2b842538ad8ac3b16542c98cacaab7556c71f561b9cce43841cd90c0ac33152c2a79126a44f10ac9135617a36205627edc047008a3f6aaedc6232bb558561628834ac271aec35986992956189c6df56118dba53c2b07c7d724724eb2b06c4ad2459582e26e8c9cab0b079406495f92b0958262538a4cac0f05440ab8125095d57a636d95e9065d58160728454ac0755242c794f0aa6b163c2fe46c78d921b1ca9a56018dbe0cbaaffc63d05454cae99585f8abfb4eac904538b8dba4e2aafdc1dd0dc21484906934eabf306d40e280c8abef0d141a183beabeb19940b184e7097157ce35d86b30d3252ac31385ea98630bd461855f1abe20be41828a26abe329c417b8c30a9a70bcca699306abdf13bc28f55ed8db21284a808d54abd757944d1533b837a071404691b0854b0a940d582e4a21f076c99d510d894e13ac9bc4f099e7a10148ad482d9e124434416840d0812443a99dc09309e24ceaaf4d4970cb9577e18195deabcb579449682ff13094ad695a854694770bec17e8a3a92570c0417a892aabcf0c0c17e8c048eef1d7c3bb55e585f20c1449555e3a92e4ff2af0c1dd0a41577e17e8c028d1f200c34740bd817a147aaeec6bb2b5e52ac2ef55138db218ec2509512977712b45dd55db81d61162aecc10d2531563e130958f05e1575e0ed952eabab57541818305124d575649d830112e945161c79144aba70dd402e55d185fa287aae7c1090335573617d8c04ab970bec5fd55c985ee2ccaae3c26129491e9e85b8ef1081642121d2c7a70749150e1a28542ab87570c52b95c585f22882ae1d54f05ee3072ae0c2f9143d56fe2b88386ab7b2e1c5b88b8925b22e122a1c3470a8656ee0558430ab5356a45c58c0305f628daadcc4dd18cd56de1838c6c9d1b3a3488a838f227156d67469115073645b2819c27d206556ce6358a3705fe300a7c0cf812b633e341fe8f7aab5f189c95b4a2985ea0c041818a289fb3158c7ec4c3985962f7a24dcc390936128c24e8c36ab5b469403a55ab86020c0c53855a9ab52281417b8b78ab530c0417a8a248a8714fc2a155a786020c0c53755a58b6e0fcaad1c61924c956860088013016d567e0088112ab3b01541c1559b89e22b9aaccc3c1078e12b41c35597893e2c1aacad32b2a8d564e256939a893730f424d8c5c9873318c61c84a918ad560e8d895830045564631d957aa9ab129ca6a558f837a0ad2ac6c3470686105aa8ed51d1b8d562e0ed952aab1313c489753cf86024f3aa53d4a70779561e2b485a2ab0b0544083810f2829560e08381508d470b5c35155438596550a2f7c53d0a8217baac0c2b5056604ac107556b8d9e075cab545438a8617ba3b6c1ef0ed91d4e0b082fb0ea555fe13082f0aafb4b1432e556b860e13ccab5851caaf750a433382ff10461a4286cc5690b4136fe2f48dbe9e0b436478290caaaf303dc0498ec0a3df42b48f79080aaef0a5434c557586961062ab9c2c524811a8e13293768cc319c40b584b88cbb1984351865caae305cc22c556f83ae24b2a6ac6d909d25352ab6c4fd09a155ae3ed87d9102a200c32d86a71e3d55a62068f0caa9b124caa6848caacf4a2426953b3a2da44541c691388f6f4e0c3db93b2aacb4274845838d20f95356a6a8518aac716541d353638a024d8aa77d4ef012d558636c8520aabf007c00d80b6aabb09848f6555ba0360e6c8075559825e0ae2aabc11d08fd1cce399851eaaab1b6458755539c2a3cac1cd8f0aaaa31b4c275851caa9f13cc1829520aa9b04a422c51ffa3fe4472aa5c26125211c1638286eea8f3134426581772511483e370920f28f1552636e8520aa8f1b7428c4e879e1e3a1a83dc7f11e253b9e83d8ef31dca0ff477355458d1a42d2aa1c3012a4155060be817508b154fe09782b6aa7b1fc4a33553b897a0fba05ed1b7017907fe2b381feaa7341f472c838f211554de3b982a6902307541828810aa6b039422c54ab8d761acca5552db81ee4b6a5dfc6d3177d2f4e1638bd2aa672b3c1628aaeaa63484c15c552f8db2545234bc4fd0d2d329665684a1194954b602d820eaa5718f494f4e879d363a1c73d55298d9e196aa93c3fd0fc1547e0ee951e8f4f1e9c29055258f2a1bb41b755238c7a196aa90d2e9241a51e2a8fc6e1275651e2a8ec67125b9546e072845aaa2b12aca89d5170a41490631e865e80db00ac03647c1876601443e0406d80da49043f05501a58a1482a7cc815100d3be677c83fd1ded3c161ff8f04a9d744dc8b083ff1e9153660718270a9af01441c154d381ce09c25bdcb7b06a51db61a0876ca3e7153c8f953758c864dd26b6c4d71ad914c60408530889700c4225529f8d9e4a7aa67c3fd29b1482e250920a977f0bf45df52a5a85e4a92790c31f1e41376e0738dda9b8f075c6e34db983b636e20cac4dd032953260179512a3f70c6c8fd54bb8ac6534aa4ec54f29394fce0f393f2a767028c9d9538382d64e0a9cfc1d9273d4d1e0ed9346a663138c9984f4d89c63d3290cc3172431516e149945aa8f7085ca5d541f8c86507a9f6c4ff27d94d960ea9364918313f446048278676209a412c33b10491f560f687d4a8f31b84194530b8dca4c2a8d7c511235d100e2a68402a8cf0204a2ac5b104514f661cc846d06a94e8625e83f4a6eb15148d9802306f2124a989c0db02254bf632593a0a5eb)) (q (ReplayFast.packedGroup 6 0x516c697831b0372070418f946b13d6342a597cb2f2a2a3604a35d46b1b4d2cbe6cc831b063a0c7c18c8b23165e0b0c53b5537805a061c04b5515a91237226edc2ff17f927ae0cd818713d5204e091831d0d96471415c82d705d6376a0d3c4ab0db2165416381f92482545440981a72a6d1cf62d885ce84bb29342798ca28403158c14f82150b321fbc39e87650402002c12e505fa782512a7b0c1ed01021baa5c6c03d2ced1dce5c687e08edf3d84233905e854b05dc07642818582094433382a50ede0a02152c7730ef60a929bcc4f303ae4de2906d689241a58023e4c7cf0f915b662569278ad7f13f499e417b82f65afab6bc1252dab077c0a956cf82fa064c22b96ceada7473488356d182fa5b3e34182f0ad9b525c32c56cb836a066ab64c5590c550d762ab835cad8f154431556c58bd20dec21a56c38c2e49e2b60c37117761b0421756bf82ee008a20ac3e108294e562d2860486574e5419556bd86e617a421a56bb885e10c436081c509295ae60df84d2882b13f420a56b78cee134a5d7c42f08621aec5d7419382fa064a33dc67b0cfe151ab5ac03b238d5ace2b586430a8d5ac62f19530ad5f10b4ace56ad875a59dab55c0e100454ad61a18359256905961fc8afa810b1fc4042822b02ca1baab54c61104b95a9e281869cad4b130422c84550c864e6ab51c5af07ad476e02291da81fb1764276903a8147028c07e56a1a69a14cc9b4520f83ba483ab4fc035009e01fab4ec05b0af20e0ab4dc64709255a6629d85350b495a5e30e826ead2b187c30d86caad27190c365861f0929578e30a86130d9504460ec86db2bc60cba084c10902224bb2b48c2f101da1a0c33e8452a64f028c993568f8bba07e42b247898e5a1e24193568d8dbe57f60ee95fcad170d9c9f555358bb217eaa08c1d9282153e6a7c9534a823504406156898dba501ab43c3e9086d5a161b893ea8eb7164436b809f24361d6c90c56838dae501c3ed87dd102a202432b96818d5617f2a8cc40b2a3159fe2ed809f279959f62a991c6a95752ac56c567b8aea1b2ab30d4252cc159e693a819ca28b44ac8a28e9eacef156c8e3567588c64612b39c10b020a0c7c97681cf02de4dbab38c58f15394e769ce82b8acdf3e5479e91912302542c895566785fa0c0c600523fa47248fab30cc3f05ea30428afc5db046e1d6ca9a44b3a2be46542599184aa6b1b5ca9a40fd8bba4ec407e8236aca3048c0a84c5598aa3e2ab09c61708a5580e2c7865eaaef591489a553180fe012c0288434a9ff014403f54ab9602163c57f49c98b720fba4d5c2db1b091fae33b87eb139525fe35d86af0c091fae4bf87ea931b166c2ce922892ff19dc4d5824913391fae33b89ab133a1fac4e4496f8dae580a4afc12f25fa478ca9695308fd71b5c33b895f0bb619e44c683130cc64c2c4b793ab05b2253c4bf81f90c7a50743ba87eaa757079c94549ab93560c84126525f8db6077490484ab275526ae33b88550d761abc302857d129e272c167925f2452166c4d584ab03ba57a2081c123057103f63dd8760808301046f640058206001407e52538ada0ecc2d1503b8dba53fa7fac0d1019e40ea753c2f913ad31567bd838d1efd29be1a29666946b2adc4ed82f7158528be5178bff05fe3152363c9d915a60bfc55a454385f229ba24dc6dd0da631aa1b1c4ed09ae28d20f4c6c12aee59447fa81e903ca01cca55965f06c61b1c75382410496150cb09925327365984ab2849b2cbe4ecab30d58519124262363c24b0d823fd403981e5018e090409c96510d661aec34c86270d92150cb09925310621b1c9ed53d980524f62905c4d72415568e14795a2ab5f19ccad753818bba4e02351c6450d454d8e33b9362aa7f192ca9f552d8af254b2a0fc129283d4fb633f93ec888f0d04223436b867a0daa9dfc503277d597e35d86b30ad259a434c4c89acbe598424c8c889d4f1aec35986c126ee048c0aa82910d31126eacb849b05860b3c2528bec979b3a9cb378bcd188d59be16182cf17cd2f361638bccacdb1064283566ba38a5612b34c6290b495846b089548ab0b5614b3482c7059e2f2aacbd5972c3d59a65ef82c31879599e2b88546accb427c774840b20f9598e36c851c869f47ac1a75661894e597e64284a118fd59763a4878aacb359644ee565b988a306417b8a52acb32ae417b8ac4acab595488083912231595e1c590d0acab0e2c1cb913aaca70dc497e565180fa3fd2b27d2bf08da117c7c8564d9462137462c564b88d24472b24c04f2c61591e04584c902fd59168c284671f393fd61258ff4ac870b145564ff5848255dc7fa45738ae60832996c6dd265a17eab20c18728e556165618ae1058a2a9a7fac5432b09390613092d29c5720d45614e199c8208547154e0b9c3208547054ea795de2b141628aa89c673fd475382151c653fd610c82131fe958fe2aa90d8aaef1aec3599576ac7b16c4013963b881647cab1cc1dd03ae2762b1bc5950b263312b1ac46108d6460a71ec081010638f274cc4631d3107a60f4928aac67034423392baac6315cc107562fa112119c853562d89fa05fa714ce291d06119c74c562b894a4a5a9edd3db095d58a61678c32ac4f54cc58754fd8dba53f2acbc4ab2b2d5896b12821904263f8ab12d09d042e3ecab11d09d1f66085c72c5621a0fa39641cd909cac3f) (q (ReplayFast.packedGroup 6 0xdaca5b88ed0f62473cb5d879511e253241a9843d06d2003a1b5c345227216bc7938539068614fc1b583890b4a4eca1b5c3ff1072020c017835311ce1e548e783d706d6212447855f78692458a9fdc17105d9434e869838d21dd0f6600787b107b13c7603f8e7a96fb092446a4a2996fa28a2786d3fb1e3a442c2028f0ca8b74e5c31f52af868e0d248a984671f053c761fe840b1e3939ee1a183451d1a39ea7e8c26105660ac435c945a9cf739ecafb8343068e1064b7288e69cf75ce4afb83431cf622147e8908104325cec8934fd1910a14e41a1853f05ae4abc2d28fd1042e449ab9dc5390a7e1692b9cc539002e07d2a93c54f2a4d5cde2ed85d92e6b2294b8f88ecae67153c2e591eb0fc15cc67ca846723015cbe35c8698ae5b23349ff89188f6f13643db572b89ae1d02b94c4fd11ad56ee1a283472b755ade1a383492d6d593e24b964eae4f027ca78c1db01814f8e0ed93e30a3d3d5680b84671ea94cc60ed932c91ab0d0c1a388d4a4a313cc0eb86d309324cc4928851ca6f70d141a3971a86470904191532386860d1c20c48d58832441c46a528b86860d1c281841c9a171b5c6854d5fa36a1f7428f4d0b814217642c8932292df079c16c928a92434ffc46148e5868e342a423c84727fe214a471c1b3066d237636c851909561284425884910a5236ea78851891b31b6436e892090d7078c9454323847e0c8a430c86127fe21aa46bc3470692532a469c5d9271521fe9bd93c88647090c191887e90c712ac4b74849868a0d24265c125095a123a191d71f11ae237442484cb11ca357c43183231091132e43188dd1092236446d84cb064701a419188d291b32374424971f11ae236447184d72e4316446b8432386860d1419183c090c72374424971f11ae028402f972111ca132c46d81db018646d43ee927109ae2362265c34706924d8c33b88630996135427e88d52e4b024c6e8572389fe4d42b90c05f11ba5c7c6af88d6ae3f17b4b8f4d5f8142076c06191b50fba49c46af93c909aa236c9a88862ae3f0d141a380b5086d4d460b9935089eb13d426f891eae3b0d0c1a3958d105a23bab8dc5e3085d5c5e1a28347013e0284b8b469f816a1a7a0cfc1df021a067ab8cc8c727fe2412b8bc8fb0d3e22a2b8ac61f08a55c4e2e2932cae23077c9f84b7d860a2872514ca1d14522df2b0fd61f09561294580570f85f24432b86c4ab094a3172263c6cb098e5a02b85d705056d5c26aa789daae0f2774aa78af0ae0b15d43258d4c9f6f07e47db41a78c7a069ab81c2d92a7d5c064ed8bbf156d5bfe55b828115c55bf60eb84dd0e655bee7c7846722d15be6701840b1a315bde25585950749297e26c84f109d2297a1d0c34d074156ce5688abf05f22c4a617c4bd0a11150ead98543144a0c14617454385ee150aa2ec53528b903aeaac80eb23c5477e27e91deadeb185c22c56f3a1e23de423690cc815b0c7c056808b039d301e1838c06960f129c24c8b06a97b1b94a5e4f9f9f3e11b48c856f1965e3caab77c3870a760fda296c52d04bd3dbeb7796f1052a42ac2368f6eade33e74236918eaddf0a4c14c90b8addb129c620445180620d4a1bbc0ab014a0fca094c34506ee04a424884510a8d5bae01796e98a9a158c5bd56e5adca452ab73c945058a2502b72c3ff1e4d5266170949904555b8e2f195be9a77058c69d56e183ae137428f56df858e2d8a9fcd5490fb61e949fc556183b65582b6ec1230ba14bfe97f8004aab3192caac56db897a576aa1bd437288d1f9e0f39650888b011c1a086ed0dd61114a214739808e15841a080270a9607b404085b10fce1ce43d086f7087a510ab55c55524990596205816520715aa62dc84c307e95a06b4a8458ac07130c4e45445898a065c28346338aae18ca9a9c617238312f422c4dfd8d460b5cb64829a9bf71ae49834db389da20d26c5d353017d128e31d84a32c0535ce2e791c1040d34ee0eb84dd24ae494425c4a1da88a28a451d8a1c9a2f34ec68b926901a534ee69d82991bf934ee6fe81b9038e0a540aa4d179bf637f468b94891b15345e68b802f081635cc6fe96811b66061c92a8d3aad0351cc6d956778aaa09dc0fa562f8a821162b0ec25120594ed628993b48fa3187413a47b9879619c40b5938326561f440d487b9084d545611c820e8917122c1c340c580665aaa05fc0bf03520312a45c6d70f161e3440a88092d02197aa35c1b9038e054aa2dc1bd05e11f1628e84750f8a1f629c3c4d907964caa981c0a12606367a995c51f24a212ea851c6790e393dae995927085030bf41404dc9859e48226e2c1f9013e176c2b293870185369e16a953e9b33176c6c0c6dd29e25a226b5d62f1ee12d865b08f2e9a5f576c9ff4a07876e281a685c343220d2f0606c96a896c34474205917c965f4464205917893d7153c2a691988deb5874577858f15d90d7e84090a308ce3daa192c53b0a6a1682191c53f0a721682187d2fd2a5a54fa12dc5530ada0eac2d24231a7aa066a0d8c03d06bd035e13c8b6081a754546c089eb14160c6c187831d06322cbc6cc829f1a1651ac6d38dc51ad62f0413c944906460c94118822f0eaa1bd412c825b01ae034c307860b03612cbe59782951b912cbea2d8d2f2a2a360418d81b9038251ac6d3819b1a1609f44fcc18713f127ae59789eb291636024f5cb2f1b4e) (ReplayFast.packedGroup 6 0xbfc3488823105248e43c893650646235445282470492213447a888921225cdc90c892105c623dc47c88f10d9e5642171c90f05c6235c26a883d1082091c46a82f72561210641e82e311ae13541a491af11ee216c36c890f0a321f6c3ee881510122104125886e9083218448785910cbe486c1679734907b0b8c46b84d5069246bcb9488f7121e20f44338869107e1b640ed851d0fc61e4442047058e0a01ba420c8611082217ca6a82cd10b5210698588d51b92216a41ec2e32e52235c26a88f7121e20f442086d903ae38943ec872d0ea622dc9859546908323dc42086db16fa2362420c2e311ae1354b5b815d108623540ea82f7108203bc399484185ee20f417188d709aa23dc48788452a420b3c420484586860d240498eb2908720f41718017069246bc46b84d52d6e057447b8545004214e498586310226210c42282fb25b5210e19083232616024cabc88a11b72092445f483d85c6235c26a96b7037e06f40ae972911ee23bc42897170db2075c8878093017a0bdc17d912f00be235445c80ef27e518e647b83450692211a171c2e30c72092c47b8b7d0db2243c42a94070fc61e446e488948c730b8c9918b7d0cde243c97487d70f9a20f49c1937b0c7120f633788f7121e0d141a488ef241623c49ff8843118519be26b84d911dd18e647b890f11f6482c42742e391ee243c1a28347069223641718639121a246c90584d7122a4ffc465866f0a321f6c40a883d064622bc2ee96bb120120f631e890f10770b1432d466f868a0d24905891527fe232c31e8313121e5474945886e8c730b8c1fc88d90d0e0c4c47b890f067218e4483883d119220ec47f971f2b7622b442a85db03b65a246cc87d7271615fc2c387e90cd619bc8fc483b91920c4c48785d910761fa4331866b0cde21e443681d709da38943ec872d0ea622f4b9c890f25cd21e62ec883d07f21a1c43c890f2bc21f7440481dd06724e2c2fe857f0f7121e6281871d11a920ee48787d71c4a4a2c43647398876555a31cc8d911ee243c31c87392b7620ec2ec85db11f6229c90584d70646213e4628843858a34ca41dc8d911ee0d141a4883b1086211e31d863d2e31210e189890f2a3a21a4281971c90772364338831311ee243c90584d70a321f5c3f4863d1076164443c483b921e236a39cc671062623dc428920b09ae211c31e87390fd21f5c46e47398bb2176c427971f108518e60b58671062623dc48781db2d121f5c31c863b1ada1ce231cc90f2d121f5c47b8345069218e448293ff118e18f439cc7e90bb2176c73d88fa8c73243cb4487d70f9a076c1fc868709ae4cac25c843f0e7220ec31c863d0fd217642ed88fd2e3e22aa31cc90f2d121f7440487d7067222443f485fb29e618e42d787b98b0e47e239cc90f2d121f8c3eb81db068a0d2439c88910fd218dc24a81150e6e027c05087b8912317642ed87b9918a5c7c4484739921e5a243eb81db0c7a1fa42ec85db0e720c8c162920c8e730d141a383492d76229a171c8d9062623dc1a2834905c61ce447788f52e6e23cc426920b09ae19c49388dff11e11ce647b8345068e0d243dc96150e72243448d920b2d76245239cc7b92c2a5c7c46c87390ce25c7c46c831311ee243c1a2834709b214643ef90ff22a61fb287fc63b0c7a22449e288468e730c4c47b890f06860d141a38349120e22b4464885509d2146404f8d990bb6076c6dc87d70fba4cb491c87e9236a101420582350cd6030c87f873922111ee646c890f06865cec19193ad0bb21ee4483885509d2076c9db921d26595cee46c890f2e7a1ee4483891b10aa13a428c81dd276e1f7499691b52e75551e97388d4a75b246c3db88ae85c756ecb0a973f04820b8c2ec85dd115d0b8e46c831311ee243c3dc8907123622b427495470fae1f7c91c88c90fda091c46a92b105c64eb2464c345069218ec31e88c8ae7f236418988f7121e0d141a488ef11ea5cdc479920b09ae19c447895471bff4ffc3eb8dff11851ee626c87b8ae7b1aa42ec891b03ba05ac9c3561591b20c4c47b890f11f6240447f920b09ae19c446285190c7a1f7c3f685db114e5854191573b880a5022b9cd30b11a923de99188e511ed575e2ca82c72bad371e36c8dc6ae6b0c8c42e48a3868a0d2431d88a2a633076c98c52eb8a8a008419188d525d6079c16d833705361ac48e28274ae5b0b3caa748c5868a0d2446293ff11f9211e1a28349108d5b9612388d4abef059c98f54c98db2243c1a283490cb63554451c63d2e5922461a2834911464ffc4554879868a0d2444893ff10f121861a283490c7618f4430491385da4c1c0d986af066d232648993ff11911a3e34787d8a96f0b2441a52afa112117c853436b8c220daa8adc1df0336245e0de8154921f125c48787b1122d243e24c84a1121d245e48284a7122d454e2e9842ea27316448e950918142027cb9a504ba1d6117c8664fdd83be3e0e08692f69cf75c7c45448ed812636e23d8c345069252c23b3c1c30d9510f619188a886d30da41a1911486d30d1c1b490d7068e0da473d915b088642441a491531e4e00bc00e85390a7e005c0fa925504ee0a3c7c192af209603440c381010e461d945e0829d053e08447ee436b81b20b8412f8767040d0da61b4854f22dd0da61a18347083257dc8b78f2707fe20e4041802f06720d141a383492272))))) (q (q (q (ReplayFast.packedGroup 6 0x46ca011c0170045151e00b8546917710142058fcc917313cca79489f913e10623b3c1c10ecd046e0eb811a90930b3c42448b78c7a575a458c3211451128e36b84a2915f077490648ad8dc25782245c575091522ae33b956c8fcf0b643f3449b8dc2126a454c01725d91cce0eb8732914f0bd451d416d82da573a452c0b32ba5228e0ea93ce91431b6cab9489f883e13fc1fb45c78a9e171a44ad03f02ca3b6a055c0ab0f45224691c85649113076438b91b524721e342b286a5065d2216985824c90f31e34197487185ea21c2112c2e5044a0b9a438c2bd2c3921be1ff802f289506d60da83368543078c9e94225844a0a82436c5910bf921a636e85d926425022433c4a72aa12196371860490c30584887485f814250421b4c1d90dbe0da242ec1d92c01216e16785910a7121560e2823c8f931f2496c418f81fe063a429c5e70479214616d862e909f005c0f2810b282a0322424c5911091213635c86b111c60bc208cc1192815212e2f695a4909307742ec8538908f129c68348438062210a422c03101a2210ea7d835490834afcb279730907306dc0df819c86531b549c8832890533a3441c882907163a1241fc6e1282120f610b8f50907339dc414c393073244023d8c02b23e51176234845d22451ce617f8b8e8cdf110c0a946419df6437c0c48f72817b075c2788093017918e626984cd0cee143a2cfc017038a02bc0598159018a05522a2c54506060c04532454597620c14500453f93be2b24aa78b028a731b7c99f443da6c2066a1b4cdc32c010d261ca9078868f13a441a43458dc257f21a1ce57071a397a19cc38f07364232171c6410e7107861798274823713b43a94119a36e1e4a035c30525610086369851c802f4c8c00b401d8f2a0d4a00bc01711ca0b8c47b890f06720d0c1a38349119e23bc41c8639032619bc42488f1105218ec00e884d03b61d043ed87cb0f8e008423f88670a0e046408d911f1e6200bc04786f30e2243a4a9b8472803b005c4728849105223c431c866f11ee243c00e80210fb620ea010c8e505c6233c0b8843d11ee18ec31c866f0db223bc48785450a720d243e587c7102a1ce4461954b0c6222dc875865b04fe11ca00ec01711ca01f405c88f7109223c431d88290c7219bc36c8349068e0b8c46781930712243c1a1834510ce141c6e39141223e3a5c3ed804700d620542a68656802f23941718345068e0d2400b9323119e18e40c9866f0039005e21e928b002e10f447282e3119e4fa40f0890f0a8a00841a2834906d212bc9ff92f7021a09c200bc8e511ee243c1a28349002e0da425793db27fe18dc29f88e7109a230caeb88888a7f4a2c21e4017802e20fc43288f7121e55843ed881511ee1b64430890f0cae165442d401791ca0b8c1a283470692005c46788ef0c72064c271801d8a0e007409284950d6210f447282e32772233a00ec90f069212bc414917e802f243c00e80170a7e12bc78e453f8f62563426a853f0b3e23dc00e8343002e0d1403f91b9107a212c4759721110914fe1a28349024a125436086b10a7214fc9ca482991ca23bc8cf863991ca0b8c1a38349119e064c47945dd887611fc0d5931e887b4c8c21e85450a7218ac47282e3068e0d2446788f9032613ac2829176887b0b8c47b8347069218e4468891103261b3c4838665087a177441488fa8bbb21042a285390c561772420c90f11ee24441a4834705c623440c9890709b620ec36787d70cca18e421e87e90a8a14e43158345084644fa21ec311062e10f241ec345068e0d2425796bb11d120ee36c85188bbb0d1c8a844fb8c7a20ea27ac679256d0c8ea7592c12222101478a42e391ca0b8c27d88f709ea21a4411832310ba2354124824710de216c9dd883e85c720f4b8e935109ea151429c82e30c560b7c01084eb0bba09d4834902705c243da41ec34706920b8c991850529861abc47b84f511de208c46a8021107a048c4d582d923c920f61a3834905c64c8c28294c30d5e23dc27a88ef104623544618281135622da411c66703ba5c3a2eec8f709ea1b3c3338313121e208c31c882911f620f43f685dd11520c8c17c92b0907b1f7c28c4829921e5c7cadd937b1152214448696890bb64b72411c34506924ffc41184f50cce151429c82e30c5623dc414910d03b60774b72885290530b7c17c82fd105222ea411c4f50a8a14e4171862b05be23dc905882305f20bf445e8829821a4baa411d20b0c761b3c333910d0d22076c0ee882310aa0c8ca1495bb115a177447f44f589f60b8c47b834506922444438883d27fe246427a88f924165c8c48f44f585c60d141a4883d27fe246447b891109ea482c48f44f585c6244427d887109ea20a447b88a30626243c42089030db214643eb87e30fd21e442ee88b10646372444f44f589aa4d4427a483d85c6233427d8871105223dc451891106260d141a386d9108a247c26b883d0fae1fa42e98843085e240a421c4d7107a1f6c40a8842908b23dc36c82e3119a13ec438882911460c4c48793511082135448185190fb61f5c40a87e9108717744588323058a5322420c2e309f621c41a3834929861aec1a2842e907b1b64487851890530d1c1a486630ce2530c48f44fba6460b8c27d866711ca23e227dc2e3105220f427d84f7122120f647c84f911dd20a617188f7068a0d2447288f90d9e) (ReplayFast.packedGroup 6 0x36742218df48a2b010428a87c11b9919be0dd838b197a34dc337854f1bdd32f692a8df4839b07e405141c383760d2c0e1845f19fe538c72f41bb837637d20e4c49f197906ee6e08041287a50fc68981cd01de07240dd844302a91b0e69b866f8cde58cc6f194e31be9097e308825e8d7b058cb7e46b589422ea2288c3bf0ada1682225c5370b41070e67f8dcb1a86117ca738df8808301040e1931719d501060208dc71bd21af435a85112712070e66a8041838637b4020844b24aa3892225c041039206ec0ac4403859e57c20e1c0410afa33ac95540418896100c3618dd91bda3acc33781bb03860a5467d8041033634346d48d0319d1112e7598cd488071b0c6ec8ded1d66100c66b844b1a2a33b2225c0310cde3384068846708961e743958101030e339a670ccf129c633da201c6c31bb200c419d8ded1a0e338468d8d271a3a377c68783ff010607bc06793390805349e7598d1499c33acc6708d1599aa144428a855f1ab6004c2a083f699c31b0c6ec8ded1d6619bc0dd81c31a3a338414a94e3008234540cd8db11a07085c0c389d299c31b0c6f68d071bb200c419d8ce11a8253940f5840b1bc237fc2018083267133863618ded1bb23acc28985111a06032ca74845519c1340e412879d0e5600c41a5866f1b8e37a42888d029a3b00c41a5866f1b8e37a428880d108ce20943ce872b1a0704040c0966c99c300c43378dc71bd21af435a81bb038614440cd869919ee142c41283f90f3a1cac38a8ce1030e0404006953699c300c4337946d1b6133560dd81c303363352361c6c303763acc0e1819b052a33566e38de90d7a1ad42888cd48d87155475986bd038607d4008801505e61b0c66cd36711d7090c96146c38376070c0cd8dc71bd21af435a851119aa0724361950d0572353a437c53d0c6119be337886f29c6541c6c9486f9a5619bc4378d931b1235fc2218ce11a563acc3378d27005209dc9348d8308ce340c0c38d632a323642437cd2b1d6609dc35e81c30a22145469682f311d64cdc2aa926903ea33640088013002a3cc4139950d1bae15046a18df91a3a35e467b8dcb067a011c1fb80d1030e3d846f0870f10dd23ae35e81c305e634b413b8d3124d2376401681871a6a37b46958eb311d637e46bc8cf71b964acc1a080d103da02046839339104934d66958eb304ee110c9348d791b964acca8c8e069a631af40e182f31a3a23ae13b855911d5112e2a6844a9a5b36ec2ac82770d7a070c17988ea9a5734c46d28d310cde35f430c82770d860724695804103ee0adc696826e9a5707240dd8d2b1c4a0552696c6bd03860bca695cd310cde35f435e81c31a6919be6988d2d04fa352433792551a5535266a18d4919d519be33781471a6d19be6ec81c903765aac3374d4f8c6214f416e8249244934b669882771a5a365c6dd8dc71bd2156407781bb0386144428a926903ea004c0cd8d5b0a0e15049b94d49ad563692696cd2d1a9233ac6964d499a625aac6cb4d319a924954698827b04f234b2698c2771a6215540fa80151a921af40e182f32a1a49546bf827f1a4d35266988277262e350c13f8dba9a63376413f8d31008236ea698cdd904fe36ec6ec827b04fe09dc0fb82bb1afe1b0c0e482b70d7a070c30c8d4e8f7f473c3df8d4899b334c4018802b19b134c6698802919d13cc628985151e3b15b41c345a38ade168a759d6ab19d53a5e29d93689bef00c497f4c8b895612846454d0f8a2614446c88d0f1bed3a362c7859313c90b5616a8a489d0b0b3ca304a5d94ba12845314dc79b8e1354a874e7ba3b6100a72fc1cd1a29371e6e38e7b1cbe544273dc4d70a2213b42758a6a9cbf371c28884f329b5395e02187049c4b07240dd92d1077605426ffc5130a22032c06884551bf1371e26a95029b8718ec36b91389957371c27584d7195529466e18a5709b629426e3cca309b632726e1c4dd09e632aa6dfcdbf09da582a6dfca5109ae2932683c045008e148a5bec4a71c492a7e15b82b905ae09ca51dc4ef106928a627c8690909b136492b42d5ab8228aa0dac2d5109a563c15a86af036926aea9692fc931b1fc43b2949892431544a82491f89de4e3234bc6770d2d246e36e85fc8ec7027c47d470b83b6027c36e85db0f7a1ed43b187210fae201492d823701860304b44851f285617f40228027081a16c42a5839d042e173c38587fe91db13c44764007800e208248cc8bf02a5245602c9242922305f4341957e921f05f4341941708ae0bc2486d3df26e1241e0ef92ad0335241605980229207080c9ce426b85ae09aa0cfc1730a02067a480c1db221923fea9684332d3923f60b181d7265523ee0ed931a8003000400580fe91f315bc2b688f780ba008a47ac6770d31213e082884e91e7030c0608047004e020c03794f7012d23c6277971291df156414788eba8625432474c02900dd1d0e2b8967a83ff1d0c0ff47c98f920b8a00bc0172be5031600b80c48cf7005c33d48e7802e5aca0bdc01702f508c600b823091cb005c9ea4109802e0422471c0172ce5237600b898c91b7005cb0b48d9802e4cea46bc0172bb9235600b958291a3005c6df4831802e20c2467c0172825233600b94149197005ca0148c9802e4dba2f5c0170bd5231e00b8a9e918b005c97945df802e177a461c0172451049e00b8126917f005c8d848bd802e)) (q (ReplayFast.packedGroup 6 0x1a3e369868f0a3d532627784e918bd443688686caa9871b8c34d54bb8d724432a59c27705b951b604583f0a8c33474107541f8b3a151aa0bc63d102a196aa0ac6d92afa2df2a09cce90dfd204e6a190511025502e16482cf00e93f1e33b86ca9cdb438c77d840b218138b67168e6d04263f1a716c219042a38b2a02c10f020e008a075c31d01d5500e0728458919f05d446753f7a1ba43441c590c0a7e3350c04588cea79f0c6c9e7434f8a9e0d3c2e553d5aa5a5c2a451ca0b11454986302924f24c126ae4d59558a19319ec65e4e65a192399410b8fbc9f633ec410b8e54a7a72b8c27989daa79f360c6eb53cd8342068c01988e4a7730d8cb2647bf88ca1efa9dad40513bd4ece0de808d024d4eb622b8840a73b0bac0738274a72b0c740938023039e039c15c5391abf631029c4c26122954e1627684eb13cd36feb1c8aa515a654ac5684a5f94be36fa9c1d38313ba13a44ef538389da566a9bdc3c10e8656629bccce90c554dd65498a8d152a29cc3db8a9a9bcf10246f352ff95aa4bfc59e4c7398e6128463c4deb872e37aa9b9ccf12d36151a87fd0ff18b94dbe323857a95572aac1628ac6a6a35c1c562533f994614fc6208a4d2e5a3282558c31b039d24565588914a67711bc8cb533993ca275416289d8a6671adc364860494d7135c535532380b204941c353218d6253327d1c2171f454c7e299853d0c554c6e1fb84c5083d44f689e911b071a45e2989c37900454bfe0fc8bd881b722fc01180db02a94bd623b84aea5e731e4b148ad4a5db0c742a390510c3a5602975cd33170142fe1a28ac29df342fc77c52dbac1e22b287cd5fb158942fe20290be9f933f24737821721f14b5628388f50a1d4b4683a8ee3081641b248ac91500ea0b3cb6f52c995662b4c1628b12a58f15ac32652bf83ca456496a52b3906a3102955c34518654a9682882b4a53741449bb528b838a06dc6a483bb02a9498e82882b8a4871b649639406a47b16ec2a352298372071c0a84129a6ea04a4a0f521d99aa4892906c6d70cbd3e668348f98a2b3043c46a43fb87f6456288fc56d2d351e2618d86cb0f12447a178c67d05e1481672c839920f947ee35c85bb20a147d620c841f07c214228f3cceb251147961ef87a2a3bb01041c251db803e02da361c8470d8546ce68e820a9beb00e48dd8df4a36306dc69a91d4a33f12b4b6b517fab2e2b0cb848ae2a2a7048402e514b85ae4dda813c46f204d450662c84d9188144e62378d12a23f19f42a3510da76a191c2a35109835a02f2880c1ab107524060ed89010d4e4a7a87fca632a9e3322874c31f0e8648f2867cf191e2a0e3c70e4f918a763e4279ac4671e6942f60729288a123143c6178418a11b42d42379088a0f333242798a62a0d311b42359130a0a31924322854689a305ec268503f890e4bc27e6c5b90d953e462a0864c97972f2c1608c3c9e6306dc0e28d3502a13c7e83b90fb0caa43c2759c1df0335397eb2b90c9072242f2712d0c121c20e3486843959cce0e548704e07826a05040e74395872a43426ffc33d067e433a6fcc6e311ba1a626fac6390a0d37be56884a1159537b613380229bd3077c3bc4de58ac22dea6f1d1ab07813786674854696f715345bd4ddf829204dc0e74dd9802a36ea6ebc1390296073a6eac8e5039d11ee06f802283571f6c3eb87cb0f9a11ec23e86a7035612e26e9c1bf038a03b26e6c3e50119120645f91f488f305ec267444981a2120423c84490e451a36346917c9b9709dc1384dc78116022466b4dc185ae36c26ddc61d04e136c68e2856b0b4936a630095869b4b16e41fb4d738b6235ca6ced16320a2406486e836b2295088616181f90441365e44487929b2719ec2684d918cee05fa3dfc0d1031200b43df8723020136260bd83e30119360e0bc8d7f82ea008a6bec49f170d35e6b2a93b29ac72a5cac58a8a91130b0c0fc88889a9f23340644d49836e4e126a1c31d0246073a6a0c9732bb534de36c81db00d25bda69ac107021e22a2054c1e50152073a110c2212cba482233fc3e70cfe5ae421b4d3185ae57620dac261036934b627c8f1e97a754cc1678bd29a5717ac693c8a90479347602b8053039d23a60238219072a23a268dd2cd1a2b54fc22b4d139f323e442318f7c9a1f199c17f93789a1b02842ec93cc825f078c97b40eb8c9604bc4af80eb004623340bc81ce922b2ac45458075058a2a3a020c04112291d0e02087429a0f0104b4b40ad808202b2263c041098d340e020968099ff0104b8847d180821f42409c041102533de020960499e30104b494ced80823752471c04111c533ae020969499d30104af14ce780824cca670c0412625335e02091e699ab010497a4cbd8082498a5d9c04123f51876020861c963f01049f840e580820392463c041118d2c1e0208b1e94a30104964481f8082207a451c04125351e5e02092a48f13010490246f18082477206dc04101b51b2e02086ca839f01040e746c3960e2c02337c1730a022eca195c1d505ee0cac970452383aa0c043c488a28a2b0104b4a951a8a270b3c2538d3286a3010448a838283874fdc52841bba9660d42020c1bb1ba601020ddc1c31bc901060e18de50376144c02083bb1bda15340a286c28a27070c28984af1bc9070e3378d130a2a37b429181bb0a9a0e5c020802f03860d543cb86f12976) (q (ReplayFast.packedGroup 6 0x167430086030f463bb46ae83bf264605640ef90811e3a006c28391e70c71420692581070a0e432431c4eed8c02166c2ce86030486106477692ed212a16ec801c59b0b3a237433d85089ddb055c01d83ab263a49ac2cd8243041a3bb498a46b580ea129c35a4eed820e23de04688d911ed01668fd82b7038a0164b484e5ba102396c8568eed0a5e400a836c5092da2288a834d06920d94c4e2a083e5262659f2af8c0d31a0a35946d0852f19c529beaf895c686ff5a741bf45ff824a44342ff86c12d8629ba6b1caa11ac624fa739c39d1ce55ade99183c2ad67079c3738336ad4b4c848e25697824a4bf4b4d8210ad2b06e40e38158ad27043448a56918f463c72b40cae1154e0b04548531d836e4c72b3ec547258e3f328f7d6e712a5455e1bc805c9f73502c61e82cd16fd3ec6ac284a51d09398698681569b9b008c6e685468d6b1ad403a47a78f4e382c7d88e610816085c7dc4ec39d8642221c0ccd50a8d0dfea9f837f070215d415b448b8566122c15850ab9cd2084c7e14e0d8bda38327dace5b215642041cd91ef1cb63ed48558eed2102085cb754ecf87fa455a706c0b504791a0634085469c173834705821904263b3a864c6010c06340c24490c8acf73ec484256798d961d0c3265673a0a20aca85bd58125053ebe2a6854f216d3e860c38df69ca7394c10b8fae9d8711b47b84e37a00a38dc10b8fa09c1b3bc470682171d8559c60df823cacc3038c13a5657807659f22e8d1e32356123424785770ba104b6187820b2a5a0834096969aacab176c9c5564f81c609cab26c8d1085d58e6999824cac2f1b1c2a196390b22571a535c4ed09d629aaae3d617180a0bfc6364f09ab8e35fc17645458a8a3c245c25643ac8630fc1838a2aa91b00b4a394f999f323df2261c41f0832130c6d24d4b987a164461d4c49983a312417b8a569447352c511948d18bd590e181830114915096a129661173158e636385430b2257c2861c4652185352e6a58a22ab4b181492795a49f3b46142308f9cac5f17ac11e562991ae1812658c5910a7d307e60f9371196112de3e684b6ac3b2c0c48f8ac8ac2f57c451c5261a4c2106225bc163096d32fe1b983dd0a8d32e665f84db197158560de96caaba705ec26955058cf6133a95ec6c123f5038e07195048bc317842bd5139954e5bfc5704d13a57a44e4689558bab16574ab07cfcd07dd582e34986771b4a10729d0d3a10a824702558c0e701c62ac4137560580ea56345488591172956362ca96708deb1bd4ac655fd9f9a0fd2af9c6df10bd573eae791349f8f1b947e355e38bde33a27e6c5b71f995786284841eabbb58bc1fb55cd897a11529b9d1192b9a4532055d4df1a9a17a405545ff8bfe4dcaaebcd0508163682ac5c5952b1631a2ae9d58b159d573e7ce846f23293e2686f8f29030e3e22ae6c3ff1e553cde79b81871f25570e9448840ab8314040d146498c924da2addc6490c9641441ee8386ab6f3e1c793818721b9566e21a95978d821aec31288d0889714f4225446388c646025fdcabb15920be45814a65860a2fea511ca2314ca0be451855918372066a746ce8d14da16544f1558f91a210d2ac6cad518f2164463b558b8b26163c568558794a6164452a55838d0a228aabfcca115ce164464f557983a6342aab9d65b0b224a3aa8cc591144d1f5694786f9acb61644b2c45b58faa1be42da48fd89ba23f254fc123153d28a61838a28908b119c422459f836e167a297c40b0a5d238e0ef88e289f71b6c27d5503814a032290ac02f2a3133be01c8cee9aa719f4a81467f83ae48522f2c5e50cfd34c630c8d5281530c7c0544b7d824634c2490c6d916f90a2e1458920a73b18849ce448b80b2122aab6c4bd082614d41fa801f0a6e1162451c1f71145555e2bb86ca87b30cfc1ec477380561dca297c5b12e6511162978444810b07b4042417582ea5a42997c6d7265d5546278903aaa9f03a4b52495f8c96257aaa3c1df2cf148ee91d916ea0ff05d417950699ffe41d42d8834e9f3311a47cc4f7da25641a47be4f6983be4ae424041bb806206ea7b2cf691eca118483f4e859d0a2f441638c5caa670b5c8e2549fadda311a7b4c45f08da3da243cc74b10f14c6e98d84188ed7527c3b58bc0aa435484a9982cb28162bbaa99cac5059a311aa90ca9328162e02a8fd5b7147144e62329139224554761f783f10a7600641074f0998be0c1c51846238c4655049094c399e1246425e5d051056d0af65e582bd1871546e8f585c8aa23427c83e84072135543e58096431591541ea8f8ac4aa0b039c0e7550384d24c1a6eccdd903e953ee4ed8ae3060a2b0a506ca39058e2832730ce5508163982a7bd28f2a3e311aa75c10702a93a9e0928ea727354fd6ae193f49d4f1b149b946c78d8e3a9aa74cab515460b1455f4c7b972231e46048c7b05022f62507ca0f13f91b1e363830505ee2b02753c9e71d4e2762a73c26705d9283e5078a4686571b6c19554e58d3a23d42834c07ab9a01d25b8d70d187a129c61b47398e722dc2453c8a7180d52eea5d9278a9c70bdc60854db8bbe48f2745c4eb1891283e50f8a490502283a709ce8b1c260ff470d4e8b88160ffc7454bdf968207e45ef53f597fa28b417f8c4884bb4fd412e41c99912129425581c8a9ab27f45bf8305173153360728d0284bb097427584ed14ad) (ReplayFast.packedGroup 6 0x16424b86030c024ab448386811f624c5400a82729f6309241478df90a1e20cc6898fb119423104526972d194526fe2978059095a166c30985550492180c3008bcd122a441c8578363821a0d8a297c059095a0e2430186010be257c429788dd137e4adc966828f282537b60868906937f180c30088dd256e32f467492c68c27155402c841f0832184cb4c94870b4a12bc2b5856d27b6528c8e084bd1a92007cb6283f68c2710642aa80590c0618042cd84ad0c26237495b92552452504c857828f2599184e2cd85550486180c300861302464bb48fa95d9120e042c98a46138c2601641d784ad0b360e2420c85550492180c30085f1122a07c44df90af021a42cc3638deca16717c46f68bd794de100c1638a0d29062f5a6f6cded1ccd42be9148ef72cf9184e02c84ad0b360e2420c85550c0618042f895f10a5e237465e92b70c26504c14792cd2cf914be2f883892be2180c3008bf30a5d42b608693169f7359947dc4b0789da34ca15ec2bd00ea2d941628b7e8d032c1c34050ab959a2b44565920b15690d26a9f84ae86870e148ee801902fd0ce61a48339068542a606794d0a14b3c942338eb8a12b05cc342509387de20b2846d2891ad542162879510a1070d145694ea9aa8a42ea71acea9042a38d2010c1db004141b62058e7c8b8f102c83641ff8b8e202a024c1ff00914206b2194d4a0f342347b84349a10a0d2472a506d805e5212834c5b12909400e04483f49f7354e49554fb5a3d60d4a7d9c5f11de93e9e37196289e0307149d94e199c3208641098fa69def1874674829a9deb588c84e907d1f665bac774448b851e122a4e4d2b711ea2722776cf011dee432c20690c69cc71064a54931b05e5398635c857a9cb734cc564452fa176401c8448e630a5e3bd271bca8f156a0bf45694deda1c6430477d852f201526fe3c486b9137d171e8f585c69bd34a8c6f69306937f4a8c983826705e6008c0de81bf00b9016674f8e3700b2090c124952d1cb626fc743958524d637a40ab49bf9cb6090c1248e9f137d396e71b82432a5a01642f895651cb6016471b82432a5a55940968e9f191137a6990897f1bd24dda71bc24900b238dc7308e9f1dd93ec6a908ae7158a277413092e715713bb602c93212b6a59aa74fc059078d397628d91b71cb939861248243078e26fa0e6cbcd039a548272ed4f12812027c53f4e3780b217c47da81571c6e0f1cb0f4e37ac4259ec92a8e371c1642ec2978e629bd30bcc6774d9391864ada678d6dd02b130565268c4105ee305265cd2af215d32de675845297e733a4b634b599446129c53742f18a9e546c1aa405985e2055c02c82492cae2d64414856d27ad2d66ac28555259e36c24e3cfb915862a441658ae085e3426402c824904860bc44dfd61f1f620c3c0e442f182ae0164b2b8059240a3224092911f27ad01662ce815700b24c340ab824905e237a402c859d04860efca96924b06c70924614850f10662f340e6c28d2599016602c824905e237a40ab969524d6166c2ce86010c06090c4df83ab0076104c6788d93039a1b0c4e392ed0b723f341f082f327861b1cafd916b06c62b224e3c603049259f499c95af259213cc8b541cd8c0618042ce81572d2a01644df83ab19e24c74937841304920bc46f4926b0b36090c0e689c725da16e41f082f324aa1a7486e916b14d6288a4e3c2430c02180c106967d19d23a7c1098fe0839b0f2492a828d0d3a0bb465b8e850932129c4e38bf3039a2d6265bd2ed07c232da4dfc05904920bc46f4969502ae49ac2ce8243077e54b465c8e5d137e1b0c92a828d1bf20bb436390dc9cbb245409192cd056e56ec06f959e937f090c12481572d2a0bc402c83bf197254b46f4926b0afa26fc92a828d083e42ac6fc82ed259a1354801906d080632f450695c70c6e075c90149bf8492107c26a900305e626fa65cc59b0b3a1804301830f122a043c0839313219252ea02cc1570b3a32e4986859d05e232e472e86010492090c1df952d220e01645e64e5d82ae0924121830f179a245408796d29bd3055c84a96929b27245408981230036037c9b382b099733bb420d4cb7937e29ac65c84a120f130a692a8df8938f31341678cb6937f26fc2508499252e4e3462e49bf937e299c6319451185126fe16784a718ad18e64df84a70932271a178c1570b3a0bc431c924b0c0618042ce859b2d2a055c9358389049217c40878107021a47341df9255051a396c1768d932192479a6c9c69d20ee4abc511463982ae167431c924a99e3049475394b119e20f849534639a63a180c300859d0b360bc46c9841f075649bcb4a815724d60924083810d1bd2479c92a828d1bf20bb483b95050c7137a675394b107c20f94aee4d938be2180c300859d0b360bc49358d930836398498e87a302ae0efc991815903be492cb4a8157020e340c52f90b3210639748549093214a00ac22f94ce8c73288c53590b485e3055c2ce82f124960434287900324aa4ada178c1570c7216741218413077e54b46f4924b08260fe40ab969524d6166c2ce83890c02180c083810d2b9a400c17885472cfa47d409182b127ce4ada178c2490be2187467495af05e2396c9578a2320d137a6121863908260efc0ab9695263a49ac2ce8de9061e492c2cd859d0c02180c08781072626400c8864639ad2a4c740ab926b0b36)))) (q (q (ReplayFast.packedGroup 6 0x24ea578caf100e9580680585b521a957c6a638eb2aa7754ec577547b8f4610c42f48384a2d33dcc23090da8c8356d432050d39f1e45a423291769f6b3ed44d050c5a8f60b7272fce5f21a64312a5fc015296b52d429e94beabbb241421a55d9863609b21b1c17b06c54796011890523c957466418591190935362b88d4c98df31dc63c8c3315aa21246374e49871a3922409c81305b9571e7bd8f8b0736388a473c8e727351886136862105e556ee02a80b6ab6b062c0c68eb8ab3f004498a41098212509a02ec05d0045560eb808ae2a76b1aa49964f77831206347bb5065a70a4ed27cad0f11f2a09f483255459fce45ec10b8e94aa8350848724c1d962613cc4f24a57983a295a640c9d1012629f263ac4531081290e00981f489ef1b6432d44df89be28f463884e318e9137e26f8c8109ca28fa26fc4df09ee290aa9dc9e50126254a8edd21119c2476c08955399942128464d5293abc618c25b9cb7316fe0bdc4fe50c7a526431aa8fc2f513ad51ee8288102a84341647bcc27d1f1d3a662a287390c3e344a608cf7908de433237ec6fd28f529964b994a507e90e76ada8a65072e0e7473b4a65a2320e6474842eb85560ab41758767039d2926a108a652ba22922532c30705f6304216ac2d51d32299416f82ff05a9546e1b38d9e95e356aca8f4a1d93ba0c1c57848b199260c1c52348a781061dca39cc739143a22c4453473991621ce450e4a5794ae0bf4510550f88560f0260ec30705f63072a82c6d90da61b746684905815e2412a80c5db14f153ee5c08a2d05f62ff2a71cb9f163225ac8e88b66943f0bd450f54d5a2f644741cd8e9495d3128457454d181c61f42a67cc33060228f29b7c6b30af5040e08182dc86f70dec9b754bb8bb6176453f51238a1e531c89154a397262e5458b896927762e62a41c4b10b6906660cc8197039d5146aac91fb23c532a6aac91fb27fd286650c8bf905fe2f225f3cc1b14aa0bfc65747c99836329c65487c917cd26e64be898913721f244db5123828e3aca45ec08d11790ca617c8328a223448c888904106d64042234c46921ed4fb631093ee988713a426b8c4285d7073c175964e824f049c15c53e7830e3cfa9d9d583041d4d96706824ca307349c12650c9acea44d222ec45d23053a66a718c3e9d073a647414c27a19209325d5cbb109b62eaa231d66718be0bd4613445d88ba118c8954bb989ae13ac5dc535d847a0932407c80f2c0111a68788469219934e60ef8d38a673478c16e5323824a12447a0c6b11e81187e4b995db0c3d460e8c5913108be460a30fd30705da187caa053138b2217e2976c59124353a2e2748e8aa55f354c17685eb2ce149861338d2aa21b0d145644f418d721b048864289851209c408f81529a73068c7a08d38a4bb03a4b23522996060bfc55d5205812602fa8fecba313fe0bfc5ba480f901e17e28fdd5db12e6484a8fac1871d1947ae35c86c10d8a44326f5c0d31bd6345a88fc4a517092ac65588270a1974fac8d58e0ca19338348d5869e9a83350467c50bb968a26d45f18ca1193e1d6c5734a1594c6298450a89f112661d6c4ef50afa64a46ac1de4fb5931e0bdc49c4dfb84c237ec9c445cb9f6a172a6c8c20d114619e46c850938a6614ec29e8d39253536460fb8a0b041a082c8d988a30032006c6c84e7da4ba3a042068e109c632a344e982f7151d2f5e10a82191c610d8e33d84d280b30d8c02c82491bda39f41b1962117ad3f467608f359e6a3c520e6c1050216065c4548e0680b30d8c0e6805904923f42842d25511e93f4e50693389d0b3a14a874fd187121b8cb1091b9249e3e9c1bf89149f6730cc63c82cb17213bd67d895849cfb5a9448a405986c60734371924f00b2092473e8ef50a0e23d47d98915238a19149ae4fb386c63e9c0e64ef5a7861a6c8e286770cea424c5e64059849239f40e683631dea01641a495849deb1b8c927841f12fe4ccc27e937b0032498273ec36317ad38ce4ec809312892f5eb328fb2941b283416782c314311e9e4a98941058224fa0e6c1cd17ae016424b82490a1e20cc5628af113ba2b9c18292e4839b1e9c5eb83630492382c7198e2d039a1034205850f1cfa084c7e941cd979a54840e692cd1a363f442878a232b46344a3d3c3632c422f5c1b18059049217c43d38497210a4d423d3c7a71de92f5e12490bb21962f5c1b18059092e092c990841f083246e48e284d507920d9c8f793392592008486487d70fc60f6c3e6879126be4d945664bd786c62f5c8654a2f9b7a28ba5ebce2d049225fc99091c5122a42bc5eb50cb86c6588485dd0bb06c6016424b8249049625fc990841f0832471426a83c92b0a24541e0850906ce0f6c86490af17ae38b2864d1ef26724b2401087d70fc61ed43c891fd26ca2b1a85dc3f906c63eca804c5b10b5e4022226d3ed089a151a81bc6d92a02195e36c865684f73de413d903687cf0f9c28350b391861a621a8c041039e0d44057802280bb22fc02e50af85e64c1c7dcc28d25593ec682891c4937f15b49a04613a6fa2b2a297cac329f64f4c958432b947a0cac60443638c0618041248059092e155430983632d3216946d884af0ad615b49ed852f1f722f34883953b106514be2b6856b2d8a10bc0e58d49098e041c98b43638c2614bc4df92cd238a346c3228fb106c64c5a7d8c59b0aaa) (ReplayFast.packedGroup 6 0x92c41981470576125cb1f93cf114e1ba499f8d1308ae14549fa90e48083091c133807d26c204ec0f28267095a0e0c6e7807d07820104acc85332b7e02a4a9683770496051c15d84971066229c374937926a24cfc9bd95cf1a265c5434187d52b0e13b478248a7a79e1a721c1c24b00fa0794a8192490832130c12388a7064a0fdc1c186e919aa2fc62aa85a0914f01f40f280c9014e091c924950304960f049bd96ef07061ba21bbc2670a0e143c33b824703ca135412582bb095a01f424b93610192229c2be844b064a0ddcab3910709a6005422b9291262a4f3c16b88f50d9a53dc6998bf103ae28b2453c26700fa079406480a7248e4d84283850f0cee091c15d84ad0712125cacc937b0a761a541bb910709a6115c94894c5220e092c05c924521ca55cc748914d2232229c79554c5acb2541a9e7c2470482578a8acd2c5241911862838832867309748bb426784820ce20bac26702e90e0e27e841e86730ce40a28139048e531424b824b095e11841a4838322b14dbeada8b071a950e0e2d3936f1fa60e0c7958f8b030e43828acd4c5027212bc2308349018e01e403993cf048e125c12591591d0a56147e9962729d213b4b1692e72a0240ea8acc5a72c6d0ce60f29249019253146a480a7014a092c2d38247092e07948ac8b8d2d1a4dbc19c568d922a271c1bf91b8ac6f42fcae8909cac5b4b9cac55621853e2a8ab0ec039051a3382afec4f31d990e0eac28d4b0b2a164c1618bf48673169c24b90bf067257441c1886f2171555e0f49556a99f533c5c854c5848e0904a6295e3852a157c6ad855910de00442a08619041e4312aecc0832d4557461a2958aab6b3a344ed8a470b222912a62c2470496051c15d8497298a169cada917aa98b091c12582bb092e5312adad18d217e3a34ac595b5106953162d394c521c1572eb0b95cf14455316a17918d217e5314b46958aa95744dc755838f2291410613c9040a85f572ca554461818e50bc039883108c208448d5853d0aee500c24a4461a85e01f40f291ed1a5e038c23088feab9758dcae855b99ece41f42339096a807079441894029a5f34bc8f65589abc6356aaabc6270d261a54b3c47678d2a1a4c3b3452395222b0c4ed8ad90a462b72861c46f218548a691489dea9bb016c01154c9a5622a3aa63c973297a1422a62cacf25ca278aa36d09f28b73a4c10c9178a88343048708e671f7e39ec83753918d3a4b4cb1651338a6656622bdc4d30d7615ea7f8c08b07e53a86689913297af2f5c75082131fe121be299886ea32713b439943ed87da141a899c82d272144b616c91c50d620cda7e2c9eb226a152c89b4fa3ab9628aa6a9d1d71aa53dfe1c78f7e9ae70ff46b94829873a51044144f45824a05521fdc40707f5394e0ab9317249614ccb104e2d9c5a394a79fc5a70dea2f3485c4f11898a51b2782d0f31cd6085c7e24ae995de2ba487c4ef99df23c1271ccfa31c7110362068f111e8a101c79f440d881a44cc2049192881b1034205912ca82f09440b253bda57a452a9b7d18d21393a5e9668e97254949be32a918aa48320d45c54d7d9afa2dfa8c6c3451a95354e6a985469a97562c6a548cfa1de39a410b8fc28c431884144417982f2233a7f6d5b914712fc629095130fb61f7440a88092482197c5f886ab12353e460b790871f2257f2762c1c501da241274ec8dd12fd398634c8e61216539760ed8e5c9d173cb47c6818721c53a0674e8fed042e4632708ce811cea10147084de7a84e49ba688cde71a2138a6a648e8b188136eeaec8dba85731414a6394c50906559a095c6c12ab20ae409596e29c1f383c10b8ec4946728e42508a32907b38a441e9576a21304342874cafa212443a538d3bd14e232ba4dbc4a1136d035e14f80d691971ac49b742098412232a05ec0bd035a56226bfc2ed294a35fa342c20d0ae61a14aab50e782c20ba2538d3bd09e229c286bd2751d6515ee365857b0cf52e8e86b8b9b09d62e8a86bc4e909de2ec21b1c3630a113c7678e83be8a2b25cc17681bf0a29432686491949a6b06dc0e28d3502a92fee5738bfb2c39374e11e8dd31a4d0dce1b9958e9f330224ac74bb9878254b402c47bfa1da439c77f90d70f7e3dd25d5cbb9175517a624b8f98839b0c7c0e6437b8bd20dea7e3c3191f8d08963538224a82b1b74a2d41298a6e04a2397c1d30e5d3766a198dd8a7e30b04a0b446183ca4fc2224c4610891450625394149887310c8a052438956490a535ca6b29b9498626e8b0c9ea317b41bac37523c9333e6678a7109b629a242ac26520a20adc2f5885486eb0dd4aee4d6b9ad655dc10a8f50917b06f40e288bc9d633b8c0c6818b1d6109a61349260a4fb0204a25927d0451423e800908f20de425c1b5902e9f1323940d04ccf89e6137466746418c823e227b1c6b3066d3b8e7b1907103123b8aac0c0df2b0143d687a9088ab0318d49f6826c9e033c0415a40e784e209bc073927e8c8b14f43229580acfb01dc118567b80f601dc01151eb8d6247aab3ac1db12cd59c63579280acaf45c4b2b90a0acd713c4b925667a5860c947d856578caa45ea288c511078d55be0ed956eac8f12646654e839d063a9213dc27b20ed590e138907f04dd58a63608d26ac435adc0ac45f78dae17daaf5c2cf058e25e2af2c03919c12646071826c927757acaf2899105ee)) (q (ReplayFast.packedGroup 6 0x379a240c3b31bcd0dde36d865886934efc614826b9a3e36fc371826b1bd62724883426b890213546e78dc31f9e090c856824906ee4bfc619883505763ecc1a481df04d512066f5869c86ef060412582490dc648846df82430d0e370c88d85f10b9a1ffc38983770c02373c7e780d3215a445c53e8e770f824cdc8f48555090256bc6e081df016e13d4a6884a894fb084c034883513290dde5738ad514fa2bac562894909ae12941bb81191cba009ca254deb8aa2373c6df90ad0dc64884124824b0902016495482952d324312240c7c1266e184c8f48035088659a4b7a84811bc315ac9ed4dc39b9e092c6df8243215a1b8c91082491b861f0499b861323d21554ad788d703be02dc1f88dc125ee066c13a81a3229e12a4b34856b0ecd12a626a86e3256e0a6c25482bb2565373e12186e30ade4d9c0088dcf0aaa42ca6e7d6692629370e02c94871b860a5437f4dc39b7e1b8c91080592d320fbca4382bb215a092434e92b70156135488392b3284e12a42b68555118512a635f86b918ea4f6c0ef84a898eb553463a4dbfa15a509c2aa85e3086a15b42d24da390de15646f04d4f8d3a1a6c4378559118535362ed8dc29a433d741fe8f5a9a2b24147034cfb8106213a644d44b27821cf25a6c5d90bb62d32175c2eb156101c629b853300e131e60208bdf806a53fa5b9c16325ad12a625f94cc874f0d3425483a687970f2c9a14aa58b225a0a52bc6d10b8a54d250fc6dd266a4cba4d5c6dd2aa9246678e83c6919b102c42748a78b6208aa427c02f1a424ea2203d19b080e55a48944831927e076c02f883114e6027c06191b50fba558403a4831848624fc02f8a9d0dba36f48658a948e7f030c04c8434880f10242038f3a8c9334546a0461b8a06068a309c015003601fa05bc04b016d03ae0758fd922850e2e1cc838a8ae306fc762438b87163a220c8c1d301260642244c613154910f66998ace882f0ffc7ea4401830e48521c1c59319a10d7e73890cd073643ea195ce4b20aa0e6c81c424184823aec79b42419eea3bfc0c490ec84431aaca9741e99e6644841ff915483cb100488541c38ae2489a0bcca5723f903ae2b085671fd5029639f93e080fb12242ba861b0c9901e60558e60808305e492a804102f2092c052807d0286051468b85a712322e34069407388961bfa020c0a500f201cc02081e502f204c408280eb279905e6052807900e601040f2823081d723340cc40c7a31a574485f40ab8d661aec34c40a58082213c02081e50879010612580410156031a020c0a50082345c063807d0496017c0758b8d1bd503aeb0f8a0b063a0c7c18c8bdf094e0882063c1e5246a0292053c11f29d5029605280a7049602ae03e85a6814f01040f288a7014a01040f295f92d56054a052c241014e01f45c680a702f201040638d79014a03ac123807d015604c466b93d50082029c1c180a500fa01e403981e50496036c418808b0f4607a42848417105a070c1af40ab814e031c052824700fa01e4039804103ca092c0aa826b037a047c0928d4d29be4774055853d217a036c8f283e906564c7caab8a5f10660d7e5e686f521610cae13588411e7e3a14b3242bd8a1236242874179814e01f45c68041014e01e403e80a501d6092c12382bd00e607940bc80db003e49540aa826b024a50b4ac2946f06563d941af432b95b22cfca178fb717b505e6053807d014a03ac4d5832b02f1137e158864926ed0cae098828d03e63a5a0bcc0eb014e01cc03e80a51356010403c8247057a335c09880ef03ca561406d883102f2022c7738419186631e426f832a9357091c02081e50496055413581252b0a0a6c9d689aa857b07940e28155020e2332075c0eb014e031c05380a50082079403c8ce102aa04940de807d171a35e48ee8533269903ae12380a503ca029c03c80eb19c250d403e804103ca055409182bd024a047c1258b8d269a14dc84689aba85e42e2075c0c7014d0296053807d171a029c09b814300fa01e4039804103ca029416d80c7039e05ec0bc844301d6092c291d42f22f50e0e03e94d70a6601f4a6f94d70a7614f4a01932284432b6461b8b3f285e08845ed40eb84965bcc420838324ba59b2052c24703ca0904053813700fa01e40398041014a35e4063952d039e0b74b8280eb272a537c045947a814b029c0f28241049601f409b82bb00820b7406381cf106205e4052852304ce3224877936f285d029e02081e5014e229eafc8158814f01040f295f902a6090412380a7171a0a4c92692550072353c1ce93610ea214cc45380e128c24ce415d81030d621ae434c917f1912233a053c041078e0794934803d2a06029a48cc31d0632368c70283972b09229e840929104cd188e3a183848a7f50bcada80f72c091456aac940f070d0e0e34e95ca84cf2dcc064cfa30602287a053c293123102968f1862313550106133807d246e099c1c1804100fa079406495f9014a029c95f926887070104133807d03ca491c06495f9014a029c6a492bf24964c5c8994377958a29f496d8ae48153384c7084041848e099c03e804103ca0ddc1ad8d4f095a4d8412083b50576125c9348cfb05ae539c8d983830d3a55140544383aa8a135488680a909fa34cc855437795f60102054c53f270a02a209dd26113c902a629f8d331b7d0106123804103ca099c256838306ee) (q (ReplayFast.packedGroup 6 0x8a47fc4f7587120ef486c8d27019606ec8604e5f871253fc72f4f71854a008a7b6c22d041928964eb951914493d967bf8e229e830a541498f8e8a2349642884f3faa5a4d9c1e04f3ba9764e2a79bd089042a3f5a5dbcbdd036a303211bc5db046d21b636b886c85070a1414182bb176d3a7674e92b69e671b7c87c4f1d8a7a1a8c1084f0faada4734009801527413c16044890507e52e5e143921296e72e5c79541298a8204a2271c4e316e53bfe0f3912c855b1b041564eef80a65452388c04f0e2102be057968698f30ecc63c4ee383ba0104ab74ecf83b65052762c3b5083d172e2a785ca9d83102c8524d8980323622532d1d714c91676b608bbb07ba47ac2ce93209d7713fc1504eb1835a443a754c05f1bd939861ee85ba9cbb076c06086d91abd384618a86cf0c7a1ab26eec1df1f11376e01d91ba9b7f44e45484d9787ea3e641f74d1f8dae1b446494c499b7e2b4c550830113cd30ce7588ee31dde061c7b64c17818649dc48d4543927623ec2a14c15ac6a462a5fec02d06a61e743958bfd109d304e0169537030e2ff600680fa97b301142a7839b042e51a2004c39b0a9a002259ec2190caa46b256ac04f00fd269656a89a5167a30cc6cb8bd8972f10148a64b758a7a4144a078bb304e52cdeacb843685674bc41594a7d8a66083a510d0f521691ea63d495268b07160c17648c78bce29f241bd2c3064a59ca3eac3730e711a9e95e93768cd70c7c18c85a28c8b282c0fb81451436051c02c45a3808209322c5cea920ed095e3358257172d160e18d81b3037e05c4af2415f805e057a27dc1df1d664574b3d9274897701049ae4471885a0ef2031c06315210fb646388da879b05c4ac082ec874f0344a2742eb8c3a0baa1d0c17b08b10e7e1f283ec84cb52b4828416984ca1912033c5550b45018e03a8a93152e0d34020893f1bba076c3ea851b0fb61f1c3d2838900c60e9c1cf883700be0d9c68f94870dfe480c23891450c6e10e49ed406395262a5c1a68041127e37740ed87d50a361f6c3e3838908e210e40d88063153646bc317911c80c72a4c020893f1bba076c3ea851b0fb61f1c54b834d08e210e436c87c501a2563440a87a503be060443a8873087610fc54c806307420d9c12493ff151e13ec545406381de162c2c181db0a361f5c3e687db102a0e2402f806300ce581c07c82bb0e4613dc3f286eb0d4e0f340b484ba906f2a4c54b834d008224fc6ee81db0faa146c3ed87c70f4a0e241d3839f06ce20dc0d88f0f27b618dc9214837952e10e423847d589d22a5a156c6b1055a36ea37cc74d0fbe49c236fcb750dbe0bdc0208995251e288460a86f90faa20dc49082430c6e1aac3eb8b37247e54ca3ead65b16ea1b7c17b8041132a4a3c3ea8e108df31be4947948f0c7a20de6ed8c49144230545ba928f106e15f47d346f996ea4a3ca47863d182a1f5441b46dfa51e2ff402089891cba596c36f8c13291e18f4162885d0f16205432c8e5d0df1304e72e87d517fa398475d8c0917fa01044c48e5d2cb62dd40ea94f510ba304ca4584972ca6544c60b4ebb97fa12acb2c82cf0689397675d857d251e2dd45fe81d52cb20b3c72e95e89d77376c6248fa714412dd65ba8e97808224c2744c6df06220b1431e942310b93986167965896eb28b40ec8a211bb631245ba8fa70afa596494786db059e0cbc3c58749102a3a2474e8e6114793a262be86590c6e18f4a488cbc96eb28b45ba965a9cc301a41114e5d894e30525bad28f0be207746ed8c492cb21f5416788492a26497c41a8a4b149e28f426a93c317752886a7d8b7514420bd44ff4b7585ee0c045ba4e13813e356636c84ab00d23562708d6ed2d05376e6ed95c51459376e1828dda9c0b35e4a6b839c891b3d042464deb836e07140aa4de78b4e4b3c02c4dcf80820ecca7f4dc3876a055a6e0c6012bb91dce1a980970f3101fe020807e80db567c9b3400980da00243b947fb8aaa15b41d785a48e23082c16b96a0812f02048de8711012d1fce04087ef0fea1fcc3f88713012f1ff4a23809705fe1cf22cbc54b0b2e1fec8fb4dbf9b7e0c1c1828a8e9b7f274c18189d88dcf1ac437381028f03154414b96c68eab5124170830b8eaa1e041854d8b8b6216bc80a4d45806200bc7604cf79b162172614c083293a4f049d44aeba0663dc253ec6750b752726767918891f301641264817acae56b23e0c6f522d912a60ef8cf68903153c42743738d625cba135c07b2cf9096e2aa834904b642b430d81a32b82509c26a848104d60e0492980410afa0c942d385a108960eec2b58c752b1e0fbc88389b5192a35c464f426ba15a1204b0a94272b82186c1a4825b0afa01040ef929919fe4ae48ae83250b4e1684961844b04d60dcc1fa856b11f2441c54f81f104e20b74aa0823f29c64dd2240c1c12b210e0634a869319aa16821a4d3bf15f50a5e34a869319d20e02135c073052e068c34a86932439096e9df834904b63514a1e90d684b70d249df826b11ba4adc2ce859b0492096c2a395af0c324c549a680112c2a1204862824326cd1206952821100b1096e1a493bf04d6237495b8b6d052a096c1dd915a84b74efc13588dd256e1b8c5b682950a82096c2ce859b24420164121951d29b5096e1a493bf04d6237495b859d0492205c12193670902096c02c92a9052a2db4862425b84b6) (ReplayFast.packedGroup 6 0xe642258d5b0aaa0a541cc85a100024cdca3893150022336419290c50666335411f856b2c7e112c02087fb117a119400a801324d25aac097825b1f8e149cac781c5281e116450a8467230d149e6d284c3220e55044ff412f8aaa1684000933728e24c540088cd9064a43141998cd5047e58fc0208465002a004c93496ab025e0b6497191e7080e344c50a412f82da04bc84a4399852a1fec2aa8001262a004466c8fdb067622f423280252d560924862854123ae18c47a48df9205643f439c81a322460fe4a25870f1ec2033c82c429580025aac99b946b052a0da40394295a1fa5aac7cf8001052a22f42329315004a416481591910732149a14ac93300025aac99b946b22fa0a2e0009315002a0ab42aa82952a1a0a2c02092a1214649fc5d981bf26b9149e067827d01f6210c39185250a4e2632499c001262a00442aa8cd8917b5aac7c643b38aaa00041d9474f84924312232d6ab1d15101e891850908320f6c26143b387024bea1b4c6010c06504a14ac2ad0c320a2c34a86930d96177c90e42878712169a000c29522fa0a541b48b61080e3d040008029050e11940c383b2810f549c3a7808690f31284b31400180020a5474a47d38a9e35ca37ccc891ff50a1e143829520b114b6055886486d300f48e5829522fa3d041b48407030e119614a8f2e880f0a548724369852a439414a8f4106d200a4143905907f20ece7979473203d0da614a80011d5639c4143905907f23d0470e802d030e51cc722408785c2021c45342a98736085cb74429385c240a20f1c1e30316062478141e3a7ce43ca0ddc8bd09265a6c35c94da82db078c0cd4101819e06ea000c2db000101e660a963508ca4602000c001006a3d041438295052609dc15d814f026e052403c840702022104b79816d06ae01dc1b483b304620aa430f852d2c2e1a1c8b8846d20b2404478a9137030e1d52296cf6f22690da60a78407020201e4149829510823d040b696f300020a1caa78ddf284e0da4b6884fd16b245c21b4c2931e82053c03c810102da101c14a88412a9e377ca13803502920d5c1b4850906e63a742258c7486d30a4c7a0814f00f204040b68407052a210401a8149077a0d5e02094ff2a9e339a111d5050a3d04062038079029204dc020814f00020b5c01a805f050e0a5414982bb0a5a0da403b82a9020229845318a3113be24cc2c883568203010415d8293052a0a1c7a082d70002053c09b814900f2101c01a82770a5a0da403b82a9049a017c080822327d6252c5808ac915e61b6c42f4101808201dc1c483f9076610640808023019606ec230cf0b030e4302154c4191d3a30bc28483e31ee1088e12193eb0446266462e8c5b2af2312a111c22313863314af98cb48447150c3c587490552088a1b4c04100be5a7c2308369186e2b646428bdb0a861e2c3a4821b044607e4a178243167d0da602086f912962c0456485430f1e1c7c3e982431c1a2bfc1b48af28fa72b24020894b0f262a0237cc6f917da317443c874b0f1a1f4a43cc21b044607e4a17824316a91be62ca82230e961e342a18999116e2f422a1c1d5292914b60c08eb3046201dc028954f091e0724b37446194c628c44ef8933147e165436d81d910f1101e03c841f000108a67be85e908de462a03cc079171902fe0c581871e8501e61498001029208a401a814f07f23d04143829500ee01e4209869d1afe43945ac824120b2409479e948d232101e6000841b09aa01dc1498149045200d4b56943d0082017c14382951afe01e4b8d8fa721ca288c53786c712762d6436c8513145d01e6000841b006a5ab40a780bf2a9e01dc1438d7f05260524114943d008207cc02f829505760934a3e822d1bbe026411c841b09aa0104203850906e601e49cd86cd22e218e4a088a3303ae357c061440789aa0fe425884fd0a86580205fc001083601dc1498149045250f401a80bf1f4e25fcae98508817f04dc01a96ad029e123c03b82870002106c14981490452010402f8f41052a09dc15d824d28fa02fc0bd82a51152377a05fc4d50a1202ac6e981f7080e3674361863904361d343a5871f0f1a02fc2308a3714c2144c5364461830e48248b48c5a880f367436186390df2086a114c035046201dc5c6400195f60002080c149026e022404580ad2c72377a000c229050e29940a780351e820a54149800102da0b6c0a481010112022c6ef416d81a611b468b4101ade62104080802300a22944aa781a324b90406420816d0dbe040425e8460820317a42034001850e3d0414a827720b207bc0678001134a40ac7a482e1005a061c08087230fe21d942968f12934b033c4d290111dae00c441381871ad1269679780cf005a061ca248ba10201000678390cd21fa4034016882701020cec3ca879d0dd61cac000487990f2088a1abc85d2cba088a114c04103e6441c0a782d7006a3d041438295052609dc16d81490452090c388835700ee35fc1188e9d0dbe143cb798bfb17c629346518b4503f257f21abd10700be53fc3099245134a35e49fb9699290e239cae1911d00620d5c3ce872b0e2a03fc60980cf1db908a616d814903e6441c0a782d7006a3d041438295052609dc613824d045253fc2d38d7918dd08a61169107071201dc8578d7f04621b7cb7990fd20123dd41d98fc51e0e00b4866835525761e5400680cf0fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8406242a196a6079c9858b57066e1ac459f84d509e6136c4f882a116a12cfe5aa8a810b2201044ae859f1ae22d2c5dd8b4f0e7f1284b41459f808225742cf8b4b01422cfc5aa804112ba076c6ac8a808b3f2d5459f84ab0e7d123e092848f0b3e10da39fcb3f16aa01044ae873f16a6163cb41473f8bc62cfc020895d16aa1b64a0387dd236a076c54080691a6e0d9c39f4c27859e2a0260ac023089e11e24d2c6cb0cee26925fecee32405071e37181c6822330dc4d48111190901e603c8f8e97f70d14568435787f2053c503966507f2281c1ab96f1042a2fce765840b1fc90d5e1fc8a071f9e0854b78400980120d5a5f6c0091bbd2f46004966087db00241f64ba18012371a5bac0091b4512a600484a8852f002414b478180121e021c0c00907011236004848c8c47002431142eb80120baa2bdc0090af52ce6004929295c30024ac44add8012587256dc0092bc92646004899095b30024a304aa380123e42342c0090d090666004819894f700248ed4a6b801232da528c00917e50d0e004834286a300241a84a3f80123bda2ffc0090bfd28ce0049678945f0024b2740e38012038a505c009217927fe0048fcc934b0024b0740db8012036a4cac0091c0d26360048dd6927700248d94933801234723a1c0090e8522f60048d06898f002426348a38012340a3e8c0090fa1220e0048cec9103002467448438012339a40fc00919c11de600487788f5b002466b47ab801233523c4c00919791876004861c81cb0024072477f8012207a378c0090de11b2e00486ca839f00240e7474f84765922364c0090dc619dc66a46c5a90e5b1a35fc2910ea11a4653584dd09da13cc66142fd95c62b7c36286c9128e076c17e8ab70d7e1d3c92b42fd8d221b244a381db0d8a2b84571950505fa219c56c42fd95c21f6440187d72472199c4a381db15be1dfc93d868f05fa17cc54894290c7618f456d8aa71b4e07dc11f856514f51dfe26a84db05422b72348c6c9128e1b1456f8ae32a0a56d49e993c90fb2200c3a78ab70cce0bfc348474f9106220411f8ecf14f51b2612386c595862b84571937f2b6a1b1455b882315b11b160ef86c51c563e0c4e346c595c61afe2758ad88d6f000419b466b88de3e3a2f7c0090bde33aa073c0e725a5191600987aa8abb00cc3a84549821a456a298d533179908262bb82088a4f57c40d145258012041408581971a290e760a3839c88cb352cac58ac288b700ec1df422190c6163c110443180822652204c6270c52151a203c00903be37521d9d69d00ce46e21d3c0af00450e661ed843686db10b420c436988da3e3a18fc549039508c60ef8230863b10240c48bfc8637185c6ad4071800201c40fa43199a721d4215ec0010535072e000934c838f0024a0941b984922ce2004c1b9171a00220e0c33f01061eb20dcc6c900121adc0dc81c1076a51d20e0c1b906da5a520dcc00907724ccc33540d388263c3a05cc63d09ed00260e380d30676282c0f58df3037200246da8e0319e6153c015804529123464b7c8d751b1a0204a3980970302061c3798d3f019600e414c8112801306e46f980d3063a0c64a448369063e282c0e082bd0636338c0e580b900110c6e5058e7b19ba33941cc8cde857b282c67a8e7b1b410706aeb840b1b6e0e9c6bb41b99be6071c06981b903824954a44844303360c6caeb96f9063e0af42058db7074f363c1ccc2e107310c6e18d8d751a3236d47018d3f1b1a00bcb20431b837207040cd854d063e00bc15e8dad14160c6c18c83a71a4a363c6bd8187042a322434386c6874f0b841cc8da12c8234a21ccca0b06360c7410a9620863f282c18d831d1a12340467e8d05053e0b8410a8aa2857b282c18e8d671ac2348c6b2829f030e08544ea41cb881600bc50581f70d92072c18c82a90be24d72004c2170011071e0208a0b03ee0db418c831f049a01640e383bb0c2631e40dc81c10c8a066c99b85550d7e0c6c18e86c5290e169413a829b263e530c9ed80d3063a0c64b7a91c109fa441c5e68398838f0db450581f7038e1b1418f83190082093402c8c79266e124c1d38a0b03ee016401a81b91a2e034c0e386bf0636072c18e831902aa01dc92a810d280a4adc15e8b591a22107c5e68d94874f072468b439986360c646ca95d70dbd0db618e831906d3000416e42ad8d261a5445142ab8ade42da14ac48328dd0a2e00092688457241421841c58efe1c920a6c0010abe0054a86412f825e0004934911a825f000499b812f1d5604bc0009337262a00540128465117a386c7218e6f029a3a8c67a836907650536040840908de14c40af870f0a4a1fc41158eab05be0b84a868e50825f0a543fd8001262a004400a812f296a3f6ca19833b117a00942aa828b00820534124823f06660cc414385a1089658fc6ec8ced19521574175897308b656842108f49229240ac8c3836d03da02041d3414d852a0004020812f28664c540088015296a0a2c2aa82ad0ff6125c00992692d560b740a68ca908ae071422583252c7e09349ae82731c1a06fca13897307ee0bcc93f84071d323b1475041c58c02180c2cd878919d9053614a8001029a04bc16e82ab28664c540088015296a0a2c2aa87fb24d25aac99b85a71b525a649eb860305d62dd4a1394ab210243f2097c001262a00442aa8cd9025e169cb4c874e825f) (ReplayFast.packedGroup 6 0x8fc0209099116a56d417e81d71166324c4d7896909e60082459c591116525a64d78c8f272e2d0245ac041116a26bc6478d99168122d602088b32d06251c4d8892f058e0bfc4bd9389130d22ce6488adf148a0bfc1638bb68e7f4eac56a81e7066e1ac4b5993ab008222cc02080510e7d22ce5248969116622d45cc89fd172a4f24767823f162d30be16395128e7f30bc183892f148256d439f8a44985f2b8c1668c8b21312b56458807484f3079c19b86b127560434317827921e22a9e0e48051824a0144249427983ce0cdc358810b15aa0434ac096b30b4e079c19b86b102162b5408693ab0c5e01048ce90591b7e2a9c917823f0392528c13c9098954f042c020807f29fe013c9cd81c91fde426410a918e90e32a445618aa710e22ada613d255286a055a60bd06f0caa4382362d3410d8a5bd436485a698170ed49a0856d1bc11bf637e882495ab481c56a91c497e701dc03d8d8291071ac435c86c127de220a149c29321f52f6e13f8f8e8e1f484438747738a9e1dca5c9c3db2d812d5e93392988dab1b6c36a8cd096ab39ac879821920e103a6074957084db09b49f6827096a754142904a4ba3de57ac5254a55807a294e00093148d0b24ec0b98684949f076c60b4a4d813e030c99493b09497254c4d082c3130128b675c8f7b08163e32508c035027a2e8406d49ef8832441c056438b871608c2240d6651dd2400484f907d010212024eed05f23ed24c6a3b94c0903b12b432645758c6e1fa2159c369204909168f683870aea0aca0a9c2e3171102ce34986950d9502b60568153145a02cc1a241538492054a056c0ad17b6293a0a9c0ad149e29540a98a5513ba561c52980b3015a293c31d920d10361f7c1228a3d1261091652980b314aa02b4527863b13ba561c906881d0f2209141238a2c848b02cc42e8e9682a7127452640b38166294c0a98a2d015a293c52a804112622774ac384a11b322e4a059c0b302a72d4c52a40ad96aa02b41228a548167092451640ad96aa0924020893114aa294c09284ad16ae079c4ee92072c1a054cac38a1105760b6c8e889ef0166292c1b880b50d3e52c43bc80ad1bb613241e1832507e92f6e24c8a4c947b1284b444245848a28f25d9c1db044109160208931048a2ecc529424583b609144ee8e1313dd2ece36c8041126212aca0387dd1012163c90d8b93847e27ba5aaca55145a2d4c5aa4b5794aa2774020893100ee017c25681db0492294cac38d0b14960dc4b2996971422474470689ee96ab1b6c020893103b20cbc3c787df2c12501a5a9c2cf13b9078648b81e10535245e0d9891696a300042a448d3aa72129c24c8ca68d7f076c469463383ce048c69e4291a60a00ec30c86bf0522140c319405180820494916927902aa01448f480c4969f565448d4b4b941621025a2cc73093e12ac6534b3f97b62e4c605825120b124fe19d833d220523766908f5e91470eec12593410c261b142b5856d0d925bd49ed41c7838e18ba2cfca9d14e6274c476839f808224fa0f2cb4502ae2cfc46b81e527861ae42a882970b3e01ec03b802304b60e7c2dd41e5968a055c59f88d70dc6092c3bf86cb10be19dc46e91e90ada184c01a81e50f7f37046d241e5968a055c46b86e30d96092c46e8613006a2cfc33b88a300fe012c7b485510efe0a5c42f856d1d4e07248f48bb3287a4c2c13b81e5086e582c36f87be967f092c6fc8613167d2d1646b810d021e041c14c83730aaa1b8c1258bb30d9619dc46e91c700b204f48f4817f07d92cfe14d8373256e54cc9774b279c622c9c4ec82fb15692c9e180951e9467121c5194b1f8ab22c7a3e8c2af0aee084400d87d0963f18641478630963746dcb444a818022006400d83ec91c704cc4714a3b8216101a4f8c2bb2ca224524e4c123080d17a62f48f7d045219ac7c942258b2245020f2c1e504492576a1293fb2101217e2a888810a8d20e60f3941a86330a4430c8318900f1eac2d2448da9261232387c03300fd0e5e1cb854d06a91bfe017854f295d167eb4c94872d8e154437f965f052d0fee11f92f883cb0fec0f29128844b272489240858bb6027c2de85c11b7223ec93880270fae48e43bd925b046e50dca25804528521c3c04282248b3b2fcc7e7448f877636c2231cb1f145d116e2318b8516ee0be45d84111822231fa213ce0d0b450e9e35d96a90f450e4e9a296d487233acc0b784fa8717042c098840683733a1c0dc8397071506e60dc8393072239fa0dcce73220902be05781b9074e02bc2138b45147620d45ab84f109b21b8c4f8922116a1109e057859f074e0104904878f0f761e2c40a8b550db6257441a834509aa125c2508b4f0b3a2d2c050885f00be106c1e48427084a1aac1b383c5089f15f432c43a7815e0e9c0dc40af815e168a1d3cc2716a90a862c8886d0d564832057cb530b3e2d54020895d03b62a042c882a105760b64a898b27169e02cc5a58bbb0d8202ba059c63d0b221b5c9978807102a1962057c2d925c6083409280af016601dc8ab40af895a0dc4a588643024a079c5a980af02a6017c03d844f074e1162227c04112ba0394227809916a223ec26e84d5107227c2057c143254e0384057845b00450a865aa8b5315021644020895d03b6079c2cf82a116360b34a898b4f024a5834256815500be01dc6858b4b17760dc436094b1091e)) (q (ReplayFast.packedGroup 6 0xbb46a1867d1561220e0b88105021604340ef81f50b0614cc1e6888315b24712568d3a523892afe0e490f085f32e2c17c8b7893d707740ed89a0919b27ac4664aa3917e06f49ac8afb078d2a1e2a092c713fd0f7e1ef841894d3076c6ac42ef8a6e0bba3e8c6b10fa1289e36b92ec855300ac154422981de08a24f2cbdb15d5190e0098d888253190c09448b3877622ca4a9c5552585247e11f952c91af29b449c92710fae1f34513937114d1226686190c6912f5a9c9c8484da4d2394a3dbc173154502f604980bc84c30984784475387fa30a214bc551052d1bce1c48e0489bf048c26f468186d23cf233cc0c7213919c605b81ce8c7f58148bd42f584722632177c5410c324a6a06ac07512d62e7c58c875b16cd021604280d5183a2c4c4f282ef157e0bd431f8b0f0ce2091c4a946718cce0bfc9388bb70fb118fe12482f581aa021460b42ef810a035460b82ef150e021406a8c1d1132225c12389530daa092458742ef81aa021411f8c168277017c94240d581aa010431f8ad105ea02143388973027620d44f289ab161a5b843ee91b5057649fc0df81bd036619e4177895303ae1a0456e81508d03017c5f9923315ee01f470646718c7e03542d1463f8082254c17a867901aa2c3c44c8897047e2a1c31f927109aa1c7217ac08513ca2c042768abf01aa2c3c020895324e21f8c3c882f515a20bdc9a742f5810a27940eb8b0109da2afc06a8b0f0082254c93887d90e5a1d4c985807481ab0924568808513ca2c0427680d505ea01d4180920e85eb092456880d505ea2afc27a808513ca2c0427686e311ae34cc6fd86290cf2125cb0f86c325c617fc83f816b1a62475a17ac08513ca2c0427682f7241d035604289e5160213b41248ad10dc2092c4a986e30576035424b961f0d864b8c17a88d71d3a18a40b58abf05ee05848878c7515dd05ae0b5868085eb0aec48a91e323f647b206ac24915a202144f28b0109da4ba43ee91b501a905ae5f9926a81ab0924568824b12a602141218a8718ea54ec9cf40858302226444b82f516261b4c3388b0f0f6e091c11f8953150e076c18b809f0bb623c45778ebb161a136ca068db911f653f499887d70c7e009c2a5808524721f3455f925b046e05ac3308081012e011437d80d50de51ede17a8b1315a21edc03a830319111ede020895315a20bd45898b0109d64d1c7ee95b28ce3092c4a981db05ea2c4c63f8aef19161f748da824915a2329c121891f150e0c0c3c98ea900e90bd63db8c7305ea12c4338850303465a9c9e186c32c3e50ecb6c4671a7962afc0b58671048608fc56881dd13562bbc654938726564f7c57b47b78082096c543884d049a1b8c9df9221174a2bbc5868abf0f6e493c57b484d950e254c0ed8899112e09243728b0f277e48845778b0d109a4f1431f8abe85eb01044a98bfb05ea31ce3378b0c97f75a244568c73161d0bd6020895317f62a1c04f81db1132225c3ee91b50186017c17a8ad104922c3c9df863f15de4f1455f42f597f6010419083452bf6093415d8ded174a01d417a8abe97f701044a9823f04864f2c5688bfb13562afc45695fb05761f5c17a87cd00ea37b40cf810d00be2c346de8af7034613544864ca989d22c02653c2bb18fe2bbc1248ad1068e2c02645c6d32bdd31fe1248ad1160231fc26a84eb083e0d245894c7f991631fc6448b12991731d46394c89960213ac9c64c7f98ea2c4c1908303060a56cc03a8fdd13c931d6370824b12a6076c9c6851f106a1f7415d91b518ea2bdc919805f18fe279417b8abf09ea49549d34c7f974a186c55f810d05ea01d263ac6e3249e31d4371924f0bc60bdc55f867909ea1eac730885e98eb096c4f24c7384922b4260bcb1315a24dfc4f24bb7900649ea5d2d3e9163e13d24dec1e72c0d14c629895208483090405649b7936e26f22fbc1a30bed2e6684c846d1ecd2c5e03a8c3d0602291a36ac63f24e10cb619693550da92a9e1e181b91b7d27f6ad08a7a92f7166ca0f49699d8642623fbc0af12da36645d647f58c02217a3f7cba128091d46a0c808b039d05e62aa87ab0b4102fe0568179017e35fc3a88f8e8d5b143c41985f78c8202b22ccc045042e15341ff94688b2f4fc43ed420f8a7a14dc107926288d71aac2fb442faa5a15cc21a4319857a4312169c42f0456037cacb429184965ac204ac291063100de01b925521c900de5c683b721ba00dc145943d03463dcc60b90df0c8211ac5314037806e0a2c2ad836512d2261c5c683ad24d237fc13b8afb07f23dcc1c4943d00be25ec87190e11b56434460b906f1df6435481a8ffd2016152c8048561005a2e942cc85970c1e182c3f787f50fee17d42f986ad0fe21c4c3b491b528ce02543c982d2930f4af4780497b8ab60a2c4b49269053600dc1b28afb07f250f4870906f21aa402c10a8fbf009e084410582ad046208b4a41850892d3156c9a6828f21c9034e2ab84cb2b26034c6a388c723d522d61ee964c9167228c2d348298d2a351a39fd43d02ad01f6020969e80a31b0403e843680430084b59804104f21cfc2d394ff00a11cfe0f38159245e04845c6882884f300d401c81568043008413c915a80a32e346bc4021ad664eac020802100a242642d390ef05fa085410c8fc32d3e39a2028c1e7066e1ac4553402183ce0cdc35880512d661cfc36693ab0392) (ReplayFast.packedGroup 6 0x3e740c3802d089248548a383ad22690e860f380a7066e1ac48e286af03c2112c6f58035004201dc0118917011a1de46f4829b19f207cc13b8389275606e48be854b07422bec1b286430d2245da1d0cf8f275a0e8404292291e3d0e8679b9633214e08547f441cfa256195484440e5839e03941d043a7842a02121c8c2e113f104a61ad812925690e1603c8a2287074c7c912436b895a115a1afc6032585037e06f8103022501c60008071002252fa194c66706510d466af920484db0c1c136432f86e62eea186c219042e0a9a13dc9e504f50be6167859110b60cbc35596cc85730ae426a84e909b24e8c57e42b987f24e0a136c6d31d624e62135c103120d09460f992c283d30e0c649416d9cfa05b20e6c0752bce01d46188c6c838b577c17c416d9c2e41b4751410dad324b3c77a410b89424ff49628878810f040c0ef818100820c8412480d5071205bc16d82d924d206e4a1a85590abe467c0868011004a125c954862f00e60c6c0d192f702da21bc0d286870dca042c28184d50ece1edc108823f15c2174c21081cd038a42ec4dc87c904d6021c7b990db08ce4302043c27d03d2021c55c8c190b1a53ca0f4c27d04a20b845f28aa90b223d620e2cf811df2033c13e80f9038a0c32043cf7303d23ab475f8e091d6a021c75b41e983d2446c7138f4f1f3616647c241e9a8e6470c7a941cd83d20ae413681cc85730ae42a7854b20790ae688d854d20d509b6136911b108a4172136c26d0df23b6a136c8451b1647ca0f4c8dd112a4dcc2a6884503d23b7c3a9904884d701d44b58b67173e2a4c3ad823f163107367578f5b19f63d720dcc16f05b649a416c82bb01aa040c0ef92b9049201040dc81a3284e13fc28192f709f626440a784ad095209acaa08075039a358a135c3250aaa0ebcacd889e839b0f048d59544837305bc16d926905b2035408181df257206e40a784ad03464bdc0b6942722ba448c4c8817308aa096c3728699047e0fec3db83a7220e55049ba883d173506e606a819982060e420cbcb6f12ea2c843ad8bbc82df03540acc10303be09ac48340d58206077c02080d5066e008448386b10c2605640b68173032e0a6cb7a816e832f040c02081df01aa241c19b86b100fa471497b802119f205be01a94ff27b5056608180d5120e008409c81df066e1ac411f81592d420ada0acc0d50082040c483815901d20354124886b0c5e169c31f41598c2609b2074d4352a81035606a82490b4e0b6416d810303be4bdca138991286a18fc081954081ab0b6408181df25ee0ccc11f81a301aa140c342810d05b618bca13899102da125c12485a7008249a40ac96050fee55dc07486071e8e41643178f8f233240a414990a882b318bc0ac812b82563e3a0acc62f20b23de41af8fcb1ce2085c6df412ba0b209f487d40d583be0b6c081942705b24bdc4c8816d0492169c93480d52a822db484391070dea3e2c870827d20a90356020960500c65bc406a410d8206435a085c6e524410416b2b80848207042c08681f50a6e14d42999255079a33bc98b9269020a056433796a70d3a0dcc95381970256051c0a186f124f23bbc78281030492144488381c90f8104ae92a810d02b21a740cb810b03ea14dc020866f254e0dcc05596a70a660f346779269020a077c43593770256245493c8a8107da426410888d323063b9c5d0805882b3042c08681f50a6e14d4299931724d20f3408281df0242051409a814702b2065c0e6819902562b6419b8ad10d5e05bc27f8f052ace0ae48dc91072c1a31ea0b7c12102b2043409a819924d214140b79419119105be0ac850507f2042c08681f50a6e4a9c0ef8121028e04ac19b86b10a6607340cb8ad90a4a04d40cc81450a6a4c5c92a92691f8a0f346778181007e006402a83f727b60e240b78e711c3a06e472a8e751c8e38ec73c904106d506e671e884e83430204466416fa4d23f140b781a128d21d120d0cfc51c16009c0d08081109e44dc73294732079068670c900482df05bca3490cd21124104888416f842e08647dd41598242051c0a2810b021a07d429a9255079a33bc98b926903be06840b7817302b20cdc358937707f64c3c416841d195644c47f99197232a2f647524159821604340fa853703be06840748ddd0242051c09a814524aa0f34677931724d204140ac90771442116a0acc91515a247b402d83c1095d04ae0a38145021604340fa853324d2077c0208197039a2b6447c41218242050c92a810d079a33bc98b88168243042c086931703be0484095815900422a8c426412b821a048411f920725f2077c124810b03ea14cc98b925524d20f340828133025623944648a3b011206e42888350837306e41e18419064631ea095d255021a4c5c93483cd02560154aa28aa682570064099810b021a07d429b853524aa4c5c93486f1033205cc074845d261e20b420e957f09663272090c3cd19de0414085810d025622a4090813305ba240c4714121821604340fa853324aa0f34677931724d2077c0ac922d024219f41e383848257042c08681f50a6649a40ef8041049a04ac678805882570104126810d24aa0f34677931724d20b744af867d2a5a04ac37386048cfb06e41e1895d157d0f3608680410cfa0f3498b824d12fe4fba1e6c883021a0b641e64883910619f60b88105021604340ef88a927de))) (q (q (ReplayFast.packedGroup 6 0x154402080350506373c19288e70b4e017c2be837d0702064c65289b7072e0b1c36b863d0cb22064404932f03b60e421cbc33b19310e4664b8c2f19310e06576894906762b921bec39112f90a1e0cd8551006a0a0c6e78287064a239c4694287a66e0a0c1b09115033615441438f8708de119c8b591630702351a143c29903370a0c0cd828706fa4cdc01a8dcf008215f41cb83a100ee169a1d0c37d020602b499b8107006a373c020857d0fde08ac1d089b301fa26ea1d0c37d266e00d46e781070fde08ac1b0964b0afa129c64c8d7119590e5e083805f193e26d4638833b00ee32543f7822a87232f9419d8be086fb0df41c1c03514a50df699b8283008237ac1be824d0aaa4364128823c86fb4cdc01a82830bee3da4985850e867702842ec8a4e85070eec2d3419b8b4e064ea1e911507124374793901922de00bc3b9406b95fe01ac4f181df0206066c56781931622021441192f71579064e042806b13c601040cd93cb157a040c57f81931616135c4a881db0e82129c90587d7087a2c143e682bb2c4e34bc9b8890722b654fc1e483b111fd066e035808713c5064e03589e30237040c0ef8173033501ae57f804112a2074c1418b05010a12740358abd09da1d043ec872d0236343c19d8a9c80d7021457f806b153a03dc1418b05093a01044a881d3030226ac27687412a86042c3ed87d9159e0b043e38803155e11cc4b7843908762c445858193145101ae1418b05010a18ec57f849d008225440e9818106fa2c4427c86cf0e82494490187db161615f43e5806b036a2abc48796cf26fa143c20983db06ce080457a8adf27ba36f21bed30b15fe0a0c5828085093a13b46fd96270879064e0be8683099e064c354850f07920f6c9db8af486772c4498592e7159d0a0e020895103a62bfc276828316220cec54e8383010a26ac3a095430fb62b3c40a86e503ce25bc19b8aaf0576548a19dcaff06760a0c588930b159e2bfc27692e90fc61e441be962724110df61418b1126162b3c57f8dfb25ce2af2141c283153a0e0c33f87e30f220df415d82db10222b3a1bec04112a20a0c1c181d30cfe343c55e87dd236a1f5c3da8a9d024a2bfcaae8aaf072210e4042952b2c4e079c19b86b10d5e12541b3823f25462a1404f938101862bd402f837d280a4fca1c8c67f0fae1f34afa8973161501ae57f84ed00d62b3a1c1caff0677129c0424283824a021457f80f7060e13b4020895103a624043a082c10fb62abc3b8864b05050c8e0ea84dd29410c7657382cf19410ace57982cf19690a4e970923125d10a462538c8684df176436e93b6840346e46bc83890082052c09c814f2aca47a406a803500fa01fc421804b23fe50d470082b104de0a447d3820129264c6a137c24d26ba4fac2f3931b040307845e640d58712080402091b91af244f40a28c551c4a5acc137814b006a4eac42180d51e565bc40c3950b22ca021c4f780ad0992578206ac389071a3c5c06a91f484df446423080872b6908be01a814b1ec654c2100cd79029e46e20f0c8331e22441a0e7c8c30dca1a620dcc55107020e0a0d0c65d258a1d020c4c4a70932299a0afd04b21e103fe081870e81f7137ca1640bf847e00d40f381b9017e013c03e871126d25a8453e942d275614ec091820925360a3431983b70d5a035e3a88418817f06e40f3823f048e45f405f8145029e3e3c9d583370d62471406b80fb0312153c6a28f2f030e102c413921502be1e74803800d0e5609fc07f4189828a3e3c50a81871b0e3c5207dc0fb1b0e447207dcf8f22fa0d2c6a2866b031203ec7e890911e850626233834b204e424481040fb88163e3c0c3854f010251cca1b884f20b20b7c1c48e8d19f2169cb2240d79f1e45f402f80371f963c1c866900d01ae3bf4335909121ed035e2d8840b005a209c90a94850f2a1e740c487f10e2a519ca2c822f11f502fe0dc81e7048e00d48be80bf03960a2c529800102860c7c16c85371f1e035c07d8e5f1f963c1cb7990cd201a0c742b1802d0816209c19d85b1242a49b41a791f30f2a0b7c2f985f51ade09bcabd860b20b103ee0a18f8f000200d4529828b22fa03ec11488410012480430f838920b209f40d0901107223c520d0c6810566061c0d040fba2fa072c01a8a5301ae3e3c29b828b063e000407d81cf1e7a100481240fb9f1e404478a802d01f61c945b0809681f73e3c0168187000a03ec7bc80cb04e241620e7cf8f22fa35141cb879d0e561c54797840b1825035e7c78745231e3d1c81490fb06d2100205fc1e7006a0cdc35886af238a078498a81f50a6e590c82c9307017e42e47fb90fb0526035a05fc1e7066e1ac48e281e10d5e00d40fa85372c86416493493151f8a00841c481b9047e091c05f82011f1e245c6f5815504f6033c3bc811f00ea570c95d81ce840301dc508847113f902fe0f09269004201dc0f383370d5e4eac0dc803511b20c8c0aa820101ba038426986910a12107c05f90f68403079c01a88d902aa07840dc811283c3079c19b802100ee0e2435986af275606e48be827703e607843f7828d0b7641641d0857d0a960ee41d688cb0a8e181c2be90a12cae08047f343a187420ee620c850f06710e861dc917a83c300d4010807703ce0cdc3578de9014e09dc35891c522fa3e3c14d81e119f2181c22583a1231e3d1c81490fb230a) (ReplayFast.packedGroup 6 0x1ac02089c105d629840e98cc102c602f466282cd06b604649d5809309ca08fc16c80af17d6027c0fc863d01821cbc38d87190eea1cb4151827d032102f666082eb0a120bac5308cc709ce000c5d683070c5e43da003c04113820bac53081d318b6000c5d6830100d60b24193878f0fbe001c1918cc0800f01044e082eb14c2074c0038c5b00062eb4180806b05920c9c3c7871f031e1b84657811926ae1e4c057400780d601044e080691906001c1758a610082270426e8cc109e204640018bad00d6316c1648345092e13540e98301064e1e3c3dd87df198a0e3c0948cba800f316c0358003296e2eb2001c0071976331403582d7058e000c66386cf008227041758a6103a613cc085400785ae33140018cc70d9e01ac1758a610082270409288b7190612b419482db03ce08fc9168155066e017c07786b1017a564c08c83ad000d0ca61758a610006331c2798cc500d60b5c163883518b50b5e5f58329036a308c0f382d70006331c66282eb14c208fc19b86b11a1e471424b84a1025a32ea194c003198e0d6462d806b198a0b3c5f583291bf6308a1acc2eb09e62982001d30b18b60d645f582d700050d6666282eb14c201ac16785430f1e1eec02089c106f222dc1ac88351982320c24b84a109aa13c465d812902310e5e27893e2871f128445643798fbe0bac1918a6086b33314190834505763a14165800317590bae020808705d6316a094c12906b210721add30b175a0d6c27e8cc1275608fc15d82d900d602bc6628beb03f20e5c3ed8775283a57fc611824f25a50d6e98586e51a9d0d6602089c1172632cc05083c9084a0d9c1ac807b077d0d6609284930d720f8c60a8077077d04a6971812506b60d64226867b14c24cf460a84f302520de466383e1071d0e5e36c80411382076c28f96e109aa29841c8c10303450e3e27e88ab037a0e2e9e1849287030dc41ed8bae85d70c84126838b020620d426a81a2831f27049198cb2800701ac020930b1382316c0ec8381049a3314a4a878f0f0e1f7c398877b072237ec611930b18b601044e081d9000629841758282800708b413b86871212242c1c782f720e641d42c2858d1ffe16c42e487f90ffe1fc43f287290006519c12b818e87230c9413289532a650e3e0ae81612a96308a1c6c10325310e2e11f8c5b070301ac1678cc486fb1a8435485fc86df09349b3963110c908c6081823086c3040c6ed431d86d245c2187c92309e62552185d2710fba46d40ed9233043235c2155c6030fe90a5659394c884bb171418588a682330a54620825d18e22b9c02089b503b21b8408c8243193e343464a93eb06ce34dc650411995ce09746388069015e046404f8793092e127c41f888919360aec1878be2852b09746388ae7048e092411f89b5193e02bc0348087015a074cb3f8dc50da22f8c4b78ca284bb328412e8c41047e0a5465186d904ba310412480af008226d40ed8ae7193e4e5c04393c901590a5612e8c41008209249d5823f05b242ea12ec295063a0c8495984d504ba4e8c6554295994201044da81d90db62b9c14a82f9193d0a5614a8be3194201044da81d9063a52543c392390f16205457382ab192a5a3c12180ae855718f436d82ab11a62eec22793208557178c450857d10c90a566508041136a076418e94950f1e1f7c5738295193e0aac175c4972ac10aae6508041136a0764a4a878f0f761f7c36d82ab192a501c46992fd06ce090c9c080ae855732844da81d9292a1e2c40a96531aaa326a14acca1109222bc64a84972ca6234a143c1032a8d047e03b807b07150076081919e801b047c076400b8416014c2174007883e106496f8509098a0f8c33840058e560014018949b003a11b400380f9001a1c5483183611dc1001e005872b000a00c4a4d801d20b203e4065800d08ce0a1c38a82eb055622cc1a5946f2dea0a5423b84b120a64d4c10080071f5215341a5820106de441c228436f8f2a1bb44109042800f41347d6904720d62dcc00396a285d7032c00682ab28de12b403e400b8e560014018949b003a119c005904e85573b7c1b0905c80171c34018872b29360a1c002846d08ce03e400580cb003a4164155800d0e2a4d4c1a582eb1dc23c349d442eb8ab25bd425f946f0c2e0a5441484851ab61b2c8f685eb0bbe15cc0dc82eb0c2e356c8218e4b2c4a336a155c03120c2393482d861728de0a542429045071e01bc2ac8d5b2062084c4748fab20ce23ac155401d963e0072114c28f23f50076018872b01f200340028715003a03bc1a5884104525b6c2368c3927523cf200ec0310e5603e4006800508ce1c541a5801d1e6a0d848c3401d803a00c439580f9001a0014143871508ae120c1b78f4927520ffc8b096db26750dbeaed84b106960d8470e90cf1e865b6c79192c10f525a8a00ec0310e5603e4005800d000a0a1c38a803522fa0df422b95db09060d847a1801d09820eec020814b1085007622b84770a9e3c647a18f47071a15841b796db0dda4b0400e437da2fa0d2c79a836188164ea2175c2eb1c92393a175c38f0736411a143c46f00090a0e081915a8327169c2aa81cb2cce4c941b08193220e01041dd933716a220cc192963f1e42221428741659dba059482b419b86620baa0c9c19b006a373c02082870506064c9f590ba85071544961832502462c7c93141938336)) (q (ReplayFast.packedGroup 6 0x190450a417581da156c0e580d324d20a6c01e80230c9250e448b8549238e01dc01b804126122beca1e824d0a5a25fc99085e105e60824209836281db156c0e580d324d20a6c01e80230c9250e448b85491bd600dc9848afb287a08fc134823d04121b0435980ab082615ec28440238ab6072ca1c891724d200f42a491c700ee01046f580d3053600dca1e930915f61d3cb4b8f1d086a115c076823f048606240c588bf004605d410484d52cae428404292971f6a0d648b8830b2c8d082634e8384831700f42ad8afb24d2034c0e5829b238e50e46f58077122e3c7401b854926125a5c22b80ed031208fc00f8643011a09d41b2927f00f21a44742909a831308141318dcc81db01dc0208deb26d2082c104863304c2190c1b78a230a1201e2069c03d0ab6471c03b8e011afe072ca1f8283006e309c13b9255261250f40769099213a422c817909f20023d9c2a585610b620b843b690971a8e3e9c9858a2501a6062c84d40eda87e49540c495b7052e1904069c03d0ab6471c03b8e011afe072ca1f8283006e495448b80411bd6309c9848afb287a104c46c808d00462d640768fa7115609340699612852f156c01e9255039650fc57d81e702aa190420988d88313156c0e5943f184e495470083cd0506245c13b804126122bec7e98249047e4eac50a82971a8e0acc0c4916b082636721e6c55b007a452c9de8dfd06ca4f0a0f1c1e31f2d0ee607f8041006601fc027930b0772184c05591828773010401980ff0c2601fc02786290c4e4c2c0208d2b049905fe309884323d205fa1d6c91505ba25a21d0c31d22390e3ea1090cc86f32c740fc8b6a86ef2d9c58c8b9f12d64744549435b817e3a521a1d0a11fce084c74a41c39096070a194c5c509de3daa157c6772d7d0aae2ed809f149d09e615c8e2a837715440dd821d8c0243620ddc073005649540ab943d037608720ffc48103a33ba40c3906e837701cc01582790aa207d4147925502ae37ac63c8435055e01dc66c92cd287a180c2cd82ab03760fe48838833150e0d7426541bb808200ac03992551bd6055c63c8435055e166c15585ab0c062204b5985f104f2154403b8cd9047a07d414792cd071250f402f8917050615f41948779099606ec9cd81d1079218dc1a1841f09aa351c34381ff14963a14901808506b2293459d82c316550d665f482c318a507fe7b381ff20de061c24041ff9ece3b947798031173207fa1a1c0ad179a0d746194329855601ccb598603005609e42a881f5051e4b3492a8157287a0a0c3268a870f121dfc20c89ef0cf6142c2988c32855f00ac039925502ae31e4a1e8283008215442d391e92d32169430188e70f56130c1f99107168a0aba191cfc31f7a117c7e0429789aa18ac6a38615099e1a4210ec21d0aa2064c19290d9052e107a178c18914b90bae36c8659258a147a16bc377292e5252039c32300565aac000943526da01cc2a88041258658fc9ae40738002092403942b39a8e1232157d5b7015908762a8931f29260aac2d041c78d2a18ba0dcc1d903aa24da051c5d905d500ae051802a831f15c4ac740a3876a0b5a015c02b014606e420f40a3831e166c3008603055629441948601038e180c528818f0056166c15584150cea16ec1f288b306460164777877f110220745be8e41050212b4535930b079218dc1d78551116a135466c81f7092e15f4101821d055e0acc0518bfd16762ff495895c913e90ace1598bfd2562296417b8c20856731345ff8c532416313a157c0af01460acc625421d892e15f4adc8e5b015e08743a687470f0a48e49938c1e85032654083817e831f22cc2a894871ab6379a0b2c5b90c061e241578a86805700ac9a0931f00560a042d3802b268215a42b58603134a059401593410ad25a6429e8781031d0a0601593410a7a5a644df85510b4e59343648d9682cb00ac9a0856f050100ae1d7835b02ca00ac178850f0a0e1a4c34a84bd0bca1eac42f84090bc601ca178c35b04b6524c98f82ab037105960b2802b80560ed4883416586b60d740dc96031e2200ac1a183590a1e0bcc34382430b3617c41dd83b50712485c73691c924aa0c8c30082ab0f1228b402c96650b5609fc3e8928302ca0a7406782f129361c8c3b2825917820b8480b42f1945a3a2c2308ec105e10d661ad81b90b3614041ac434386b60d0c282435d897a4d4c00f83f086b700ac1da883286b3524c155434384b6141a194d3c30efd0bae36b85fc805700ac1dd83b5071249542fb81b90be21804301859b10be29440e385ab0d0e0a3c2e687f90ffe1fc43cd82eb218240e480794491e150bae2a787b108a2388a015c02b05760eec92a8e8b120e02b2015c3bb05d60ca40158e5886530c8c0a381b90bed0c8e2a886010c0622046ab42eb825e427a015c3b520fa00ac80083890a9e1f843cc8ee9012e41ba16bd3931816005436242518aaa15bc9348d9304a10a8e20f811880a70064029817f13290a06451835d00b1063e1ae8147220e17da094c4ff034502f69cb8a96800f006c1a14003998a001c0018129198e18bc11f82eb14c2000c5d68307000e079c03582cd017a0b6483b40bd815e0bac5308003175a0c1c05e806b17d60a040fc8c2302fa24ec7e54129998a02f400382eb14c201044e0867706b6046411f8093015e1c7404f84d51cb902f60038003175a) (q (ReplayFast.packedGroup 6 0x3ba447487030e121c1c3f886ed0e4e1ff4a21847708423bec13f80f90c82104c78d94811da9108e1458f0a8843032c068946f1e49100601480231c290ffe5ca8c0d1bf656121eec09324450e363338d2c86ff043464782cf15bd06c61bf85ed2b0a10848d8812305760e34020810d26ba37ec1ee92f303620ffc7369217043228d21eec1f30d4608142a3820303e246c41ee86a7051a4ab40c443ff821a169c97981b12de10dfeac28123057610841c68041021a169c1bf8dfb07fe11944c98c3b186a28ac43490e1031a35c21ffc3ff08020bdc73395fb21c2434477d90e3004e152c59e442180fa5614020810d057647143608613006a22a49ae4415894e02ba200cab7059e303a1ffc9db059e291a16ac63b03b6481410c9036821b56144e386a302460aec0f985df021a37ec9908865238a4ddc03e8cef071a055c16a849704c214ba1f8cdbd18f90fbe75381c887db040c5ab43e5803e004c69343b380fa0eca1e6c62f167d0e9e0e484af21310e1631e87ec86c73bf47bc876f071d0d6e121895283a307447b34343869649142a7854d037645e218cc1ff1ecd0bc69da868e85df116c97b854485670fbc1f8853514850a5e2838fc70a1d02a610b80a881b30b8406c42698b1e164c04242639d06046204ac03b012902c6081855b0046098c01d804112aa2c0c4f381f5051a00dcb59823f1226079c4d5906515122b04042960d066e129c18b809f02c22c2435891e126ee0474559403783ea1b1c6bf8d53260e02c401b425f814a00b412e869d15f613f412f828b06e60214b2b803b069212b4a70855b03ea0a349bb93ab06ca09dc24b852d00d613540778ee324ae1f6c84787c708ea3a1212fca1b04be45c2131d2690532439212fc3ab1436154c34e83731bf24c3427e844b2a9a1b0a082c10524aa094612890e481b3036412f4105814a00b412e826324aa09a42be828b020909a6134925522f60eac89f426984d245e40dd917c84d30d9c13482971d2a50f48bd4297804606ec39a426986ce00ec02f83c50aa60d94139826903764542139c1bb1e5d09a61b3805f078a011c34383890106009c6ae83f9020601bc38191cf2d4612c42844263a4aa0294016825d04d2098c1d483b7076a125c26a8389007603bc74a8df122f644fc2a58273261a0d941fc8f2f22a2009c14590a1052e1944a5c87f3203d0a5e2d780831262108c013868b0d121fa441587c30f9e11d4159888d0b5e158419e854b052e1f92159c02728ad0a5e023833d239e1bac22295f72d4509ce2ad80a484c71a1c13190e484d31a1c13440df851a037a134d17d04c70a64317425d971a0292128c68d22ed016e027805b0789083e0df88a9127505d633d8478805b02940168121851600f601e802324d20a64107405784c241ba01ec1bb007a09244a990a11fce084c1ad403da87a06ec1a181bb21ca06ec50d9269051a154c2b78d5304a245c40908b58805b029402b828b004600b410481bb068500b6145802302ea06ec01e802d28d900f67118f8b04323d9a016c023051605d40dd818b0b62098c01e822d0f5e0fe4016825d24f9098e14580230417082c795425d830e09840e8420b9dd2086470a418b84c640020bac24302ea0a2c0118dc300cd05d61458023041d03b62a3861d0631015e07680a502ea2bec0c581bb0412015c106820b003215cc0059269051e09dc2ab825c84c7406c10c8e3e84c3399c10c90e084bb15dc29e853b0c561a1c48382ad0c82106c1fb8fc7141a41bc800909f1dd21d548174057a4d20a3c01e8557130e05a41b2821b00ae57e4315930b06dd086e15a92a52786524a0c5c18b041f3a548bd821921410826b1296231c5e0854748418b8ab600f48ec815682eb0a2c05240ed8046029688e82092072403c88d8f0b03760a3c88c94351cee03b42af8071029a00547e782df234e158c10b9447053a0292076c20920720a3ca1a8e770376446430c855903163dec2308f0b005a403c860911b02ea41f4076821900d6083c16f943104e5083e040825d286d08260c58f7b08c23c2c016900f2182446c13e94490eae1ca4a4d418ba4aa44720bad11d218205d483e80ed201e446c78582490486092c0dd92550ab24c847bd818b1f4e0a3c6a390391fea444c3088dae8317156448a81f5238a0bbc008836f24c905d688e92551ef611842af8025002600442ac8001201e446c7858249048617c416e8123037644642a589dd07f2441cad286e30c5a5174ad1820e81db09fc88e92551ef5034e10083c1128d01e69a193af24e100de4bf824c8047034c2ad81cb287a017c01e8afb238e50e4984804124d200dc011828d00ee152409e87ef280a35fc20d86a709aa01e407682492756142419b86430d6202649cd863905e2074c06191b50fba088a076c0770fde106c26a810704561524020805f01da093445487ad2a9e52c40ba80ab0c721b0c178935d03a607dc0c58e85094e12641ac830b1995062e10d874d0e961c7c3c692092cae48cc62940ed9f4e2d6203cc55b007a471c069926900460a340e580770fde041c9848afb083635fca1c8549006e09dca1e804100f203b47d38175acae29ba076c24d11521eb4aa78d9c80f3426411f80fb2cae45b41d38fe08047156c0e5803d008250e493480d305361524011864901da05d412481e70c66055446c836500f2) (ReplayFast.packedGroup 6 0x30ec19882fb181a0c1c64894bd0336186412382d9234e184c144419b972a062c1838c9105f64b4c606418b80062e5407b81811ee6051c5c6803924aa044c0b5c0e102bd05a6304860d0fd10016002879c82cb156cb5a415b9e3e0212097c34504922e12090c359058e0b3c5e740f9a63e529a076d39b074d015e48a95648067010402b92cd0066006c2d3829b17be08048d2831916ca2a4416380748067015c0208613003605140a1803300fe013c0768021049a349c35d930681db00cc02094ff00360ee40a181450206169c10096571926291c60782ff21c9015e020861323d2006c02b8103028a050c019847b077253fc02780ed0082006c010824d1a4e1b048e285a70402595cac28c93187a291c182906e81db006c8d48eff238a58a412640579c02029402b866b2df645dcb6d841880db0ccc16d82d91b75015e01b801b0a45014e00d8678806f169c00dc2430be200c400d805300da00dc01180a5005e0d0c20580590dfe1e643fe91f7004602942e5852900ae03b470080fa81db406c8008fa5042a2dea02cc02304960e2410340578b9616c480f4037803601b402982430be200c401b9269014a0164017840b2a5a08042e585b12036062c6f29012806f014c00d806d048600c401b81f31f4e399c87080572016009c2a581ed010216c4872828f24aa351c81a8f7321b6033c1a0861123463efca96839521a2011c3824037849200c403680530036090c2f88037005a062c104834b005e102c2d8952d0402172a01bc01b03e23e9c0f9805312fe092c6f686c7006e3ee4179406d80a6006c121824b22f2427c12490e300da516c74980ed03e63e9c0f8917d051e37b401b40eda4d202945dc839b021901b6036943522f901b68be801b0486014c4bf824b2642427c1248fa700da4fbc80e90e322f20a3c92a90572c2a0b8415a942d29d208547f2406d83e600d4871917901da3f9410a806d006d03b6a16914b00db38048be405380a645f400d805322f20a2c0528343000200c492a855f08863a2c0098e93203a0e6c040884f07f2441c41981c72b49014e00d828b014a0d0c018802f0486092c2f8840b00a649542af844304920044036808123ee16c43ff85cb0e26571ca9b961a80db0294000901b2ab638fc80582a91f4a01c479f836f12b9014e018828b014a006c2f880530286407c205802f0b620e742e5405380620a2c052840b005e006c2f8901f0b6241a42e5831d029e535200dc55501f2006c0298b8d1bcd014e07c81bb0be200c4097828b014a102c529802502b65aac80f80810b6247dc83485cb0ffe0c7487287130ff654dc7b2401b848615540dd85f100620e242cd801b000204bc14596ab14a601b405280250816172c2d586010c060924076401b848603e42cd85550376092400d9317051a364c0298059259a0d2c09090a1020a4b22029c01b262e15542cd828d1aa603e40dd8d930206041c01c824925064d9c77791ed130e4a6c0298e9f007a0d9404290650d8e211c87640538206014c4ca83e1098a0ce200dc0f90376055c1da84ad00b201b494193671bda05a400d9289053625ec13b81bb076a491405284ad0aaa066c1af816521a6106496a40f9848603e40a286030c0215540e5933704924dac01181bb16a2041c0f2820b00ee166c0b587ef220e106408c86df0a1e11a2105c0f9028a180c300855518f206ecb4c83ef22e103e6301936b266e15540e580350376092c14d80f9077609740a58807273a210a07cc6030aaa072c99b8601147e06ec14d936b18f200d4011824b1bd6563c0dd83a104ee4914052819b100e47a407c84c3220e04620cdc5f100620e244bd85ab0b8e3e347458df681f3092c40391e90c2636c43df868304e902c620c8118812b2db45ba4031833600c404a8eb88063010410580311df63ba405882731e56153413f96331e4a03e4797420b84e602c41a583892aa6081e5ef820081f33bec77492551d7209fc76a8041016209cc795854d0696187c1148edd05c2033c5bb8abb257607c4105838929fe0802018ced51dd202c407c861f1e5e495475c846f08da3ca4793803104523b72018c55910523bec92a8eb904fe185c79685b105c2033c01887f10eca089c1038259045a3c6c14e829f097a4704765801b27660ab410840319df60b8405880311e5a0d2c39187f929360604159868721210ace30b8559016209cc795854d0fa61cf478d83f9097a517c286835d090a2344059419b83363cbc18d80f981623c94797846701f1066e00082731e5602c476a8efb08020b7c4b982b31e360fd4532819b00e214d42a085b91d96072ca698e15053a1bf21facf2d0b623cbc058834b07f23cb41398f2b0a9a110c92a855f1c2a554c75c80150f625bd47929633060e2112159c2731e5602c410387571e5e1e6c22188251c29066e4b980410002299403882b307ea400c70691a12952493c35d819b0499100605882731e5615341a58f2f088649540a695531d723b74067827d257509762aa848e81f3495475c40b18056108c785802302ae025692a8f2e80573c2c015855b249a3c2c04a802b04be097450d8105005a02c204ac02b1e16025412e83a9260a0fe450d8f2b1e2e041479684ad1dba158419e854b27a23c94308928d1da900ae7858eb91e5e14ac78b8afb07f250fc70a802b1e561004796854b0846))))) (q (q (q (ReplayFast.packedGroup 6 0x509c409404b8712012c081804d21ad018e08183928097012c1c4801b0b4e125c15d81df02064bdc063814c80970e24025801b0b4e125c00082bb00ea040c30d81a309aa490497583490b1e5bc2025c3890036169c1c4804b0712000400d82bb03be040c24d92f7034650940e684d524be12ac13c8519038a1f6c2c78b4f102a1aaca94404b8002018c00d82bb04fa012c0f490e08097012c23290e08097113403a81df020648241a288350f1e1e1c24b84d509b61c7c3bd8393033a4e8c02f815d02e23334025891d0f264a1c61582690a72203c67b82e505ce175c2e082530eb109f6031859521c109e66358bb300b1018e00d806b00020aec081847b0c364f2c031814d0dea09a413c414d9f16438413e917b029a415223dc01b00020aec317961f018e45ea23cc10302ad039e93980e6870b0c541c24477879212d2237c42b06e911b658d94f088d310ec0764463a0f24a545104461982243da22fca950d7e0e7a22ec2050b45116e98c968888af42d4937919488ab17fc0e44435906617da0d6d12f035a4f8a1c1c3b127d505e60dd83830036112c2aa801b00120eec86c8deb12a605e419ac01b097505e600d80090776155486c8c791bd610d499b8193287a0a6cb388bf10ad60c944a981791cc60cd48e28bd088a30c5c04f873684834b7c41988d304810a064ca8141026a040c20c841f0ea2131414041b9815a2e4417d8c08808301040dc40d38082034a227c0412b750c3e020830e889b01044f541978082065a224c04111ad1116020955e887b01048c140b7808202da217c0412ce9108e0208fb48843010450a4401808229ea1ffc0410f4d0fd60208e3287e3010452543ef80821faa1f0c04112550f5e02095d4874f01044b643a1808225d21cec04112cd0e6e020894c872b010449e437f808225221bbc04112810dbe020892286bf01044a2435d808225da1acc041131d0ce60208984865b01044a1431d8082249218cc04112ad0b7e0208964859701044ad42c98082265a159c04113510ac60208992855701044d842a98082251a14fc041134d09fe020895884eb01044a5427380822712138c041138509760208998849b01044c5424b8082267a123c04112e1090e02089ae845f01044b14229808225aa113c041124d082e0208954840f01044c141ed8082273a0f2c04112f10766020892c83ab010449b417f808224a2098c041127104be020892e822301044c0410d8082273207fc04112c103b6020899a81ab01044d0407f808224d203ec0411311016602089a280af01044a7404b8082272a01fc041133900ce0ea832c801301340a78497001200d403e80410c2600fca1a81f50a6e012c77f82710066010413d8830806700fc01a81f50a6e0104309807d00963bfc1388009009a053c1249269286a00dc1ab823f04f658140198376809700d401f81f50a6e50d403f804b0082184c01b804d029e002403e801b26ba1b048e2891504e209ecb0290b8809300dc100403f803600d403f803f009a01045ef8037092e002403e8057261601241ab802301aa05bc68f80ed01fe4bd402c40ff82de010402f859107e226ba076c041009a053c1174059814a44ec7c58fe3068611442b39524809300dc0208bdf00ae01ac985807d00be008c06a894705fa0aac19d913b00923f8a02bc03500fe012c0208bdf006e01340a7849700fa09340f988531f62008c02982012b09013601a807f0096015c5f6805903ea14d42999269286a4cdc02091e900fa013405f936526361bcc0f08c6e809b00d402b805903ea14dc9349435266e01045ef8009049201fc025814905760134020861305ba4bf4ae181c9025e3e542318a2f09ea151472f811080af00d402c9269286a4cdc03f804d00822f7c004807d0042456c08680ed00ae03fc1b982b681db0084076410d806a07d42999269266e01f402093650de6271c18c4059806a01fc025804d00822f7c004807d0002008401b8059049a07cc4298bcb00460804ac2831880b3000401b802100822f7c02c80eda64204340764057a66e01045ef926900ad03fe0208e5f18922bc42ca84ab231d002607f81450286008409e8103008204c401a807d05320a340f98b8d00fe210c158804b00364d742d3824d0d821aec95785eb02fe18942648009083a20b45e686f52139037e01c80de838f16bc3ca8799239e1ff41eb949d096254220cdc2c9059602120c5c099035e51fa0b7c003191e05bc522818b1876129c2768b0725ce550c1ff418b8006323c0b78a45094e062c0cd8b95261632446878c0d036a071a0cdcc8f03160b34035418b8316066c9d58c908337323c001816f148a129c0eb929f2ad6343ca958637172a30349c48bdc82df323c00184a7033605bc1a28c3a838f2f74163806a833705bc1bf8c3a82df05bc0c5c18b0576000c02082db135a30ec64781d9292a1e3c3ef819b124229120cdc041135a0764a4a878f0fbe000c081834710ce071c63b418b8316291415d8003008226b40ed819b05b2323c5ee84a72a5618f464884f70dca206c91087df2e5632320cdc18b148a040c15d8003187648241a3878f18ee1f7c0cd81c78c3632420cdc041135a076c0018867191d062e5ca818b060230ec12389ad03a60bec60683071922428c26a819b092e053c0a38c8f0fce1b645ee85970a39066e5ca818b0602) (ReplayFast.packedGroup 6 0x5c9c3b19397285653cc02185630a96009a0c7c23f187d034e0ef810302a9014e547937f13a5004e134806a800b0014004801105320a3c00086950d26004c0dd86270c52104c1e484d503e2014c20482ad0e86034c1bd945f031d034e100816f0412034c03c8ad680a7002414c800113fe055c24b84af2616121c1298053040206c2002c6950d26004c00881bb0c4e18a4209800507820f1c3a18cbf081216dc4ff81c5207e000424540058712004413b801308260fe434381a5081216ac14c8031014a00bc1a1963b06a63a2c0028f8c834b1a543498013002206ec20984fd0e860ef429d930b029604e43a883f701d74fac1294011837600440098b6d09fa1a542ac80950856290c1fb4011a86a004c209820107822db428183f90d261a542ac80950c62069430b93db08aa4374115826703ea0044040823f2c61020649f80eb0ab218c43038687045649540278e812c324a34811801b1ead013e55b89db05f62a42009c6950d26013c25e9221010206ec0098b6d07e625cc2ac8afb012a50d40d281c32a1e4f6c1008455247606e486e40818d2a013c91084bd09621a1c14c8afb014a00c4147800104ee02047c68e8b22ce415c84f84670ed6298c16389de81032bec052802f0816153c08c81bb1eaa16c439e80812c761fe41c487f10012229c19582e12c35013e283810303d2141c3498695284e00046c2825304d607c400b823d009e27243cb41e996da366c0f485068027004c3cf401b803614fa22ec01b08b9166600d8bf08067006c019416f803605ba213c01b084d010600d80408387006c0e1437980360de2001c01b0005064e00d819280d7006c03541978036065a224c01b089102fe00d80be8b2f006c5a945938036167a2c7c01b0bdd09f600d827c85fb006c17e458d8036254a111c01b0445019e00d80668b0b006c41b443d803610f22c1c01b135515ee00d8b38818f006c0634577803656d22b9c01b285d119600d84648843006c2104571803658122b7c01b2b4d112e00d844a864b006c192456b803658fa2b4c01b2b51159e00d8bd28ac3006c961455f803616822adc01b0dd1155e00d8a048aa3006c5bc454d803630b22a4c01b1639150e00d8c508497006c12542478036091a0eac01b03a914e600d8a368a63006c634452f8036300a296c01b18c914a600d8b5c821b006c08640ff803603fa292c01b178d148e00d8b308a43006c5de4519803627ca288c01b142d143600d8b288a0b006c666450180362fd227dc01b18c113e600d8a6c89ef006c5a344f5803632b2277c01b173d139e00d8c1889cb006c63544cf80362fda264c01b19a112fe00d8bb4897752f437282d9117912de03a801b000602bc5d48a97062e35321dcc01b2cf60ee225ac8c3247912ce2a791f110150b4e2ac92730c5608ae2ac822b051e4b4a115d2730c61038611580e105a512a611c8126816f02dc5f644179176105c7ef449f9e72051c75e440d874a57ec6fd86de87fb3b2476883fd1d8d02261f98ff1011226320b6c16d0819126e79986df04c10d462788350892b2e64241448f813a030a122c245235506de0db88c50a764a6a246c1150d6a34ca14bc087052d1216b4e959d0479113e044844e890702940118e58880b1014aec4481810e1ab223dc34b040111a648f83c082db05b410c95108863010c0229400885f074c98143eda192103408c43dd800242621d2c01b188e527c6228431154a2b121cec4b70fad095e022802682a708b41294117822e1c12013c5b10102009c03787050e061c1c3f887e5012e095c4534115874a054c1ce801b171604544fd8b8509da01e41e49575005a2a3a1d2c11513f60e745c0809300610b5627693e283174f7c47e41539706054c5bf818b00360e949f5418b80ea006c5c5839d162a176c08a89fb03a6218a0a9c1531706062c5c384ad2ca624520c5c11513f601d412980b50bda18ec1c4801b17160e7451e84a10fb61f5c3ee87cb0f9a2024547931310da175416a8b810e0210cc0c5802d17120f2422d935f0f610b5600d8b8b073a28f43ee91b509420b520a9c07502a6129c5c24153873a04544fd81d300ea006c5c5815307673604aa486ab22b1054e00d8b8b0b222a3a08ac115076606645bf411587662dfc2178497095a01d45c38b850db218ec29087db0fae20543e68115057654a45c7866f02a6135c5c441538206077c33792f72b7904561d98b7f00ea1b6424b842f0a421f6c40a87cb095a2e1c31d8b850206077c0a983dd02a2594408a8b6308fe0b8c21c8b89235e2e3c4f8952887bb2e0403a801b0326281c5c58031151e16445974153970a12b45c38497073a006c5c5815300be01ec03b8139080e026422d41538206077cb2883ed16c613fc0a943b3873a0f741d98069151d0f7602583890206077c24b8f451af90ece00d839d085e0ecc5c18b8b08b6027c58a8a8f2d164fe21d2cb8b151e164c1ce8b8b06ce1b742178a8f00d2447c1d243b3876636f41ce43b38db201d21c9d2c501710e36355853886b711a401f42e79d9e147a172c1df2c0d042e36c810a84fb0e241d9427999020e5212dc1d307b9083e17f838c836f06dc10742538036168a124c2490b4d07a60818eb2838b28cc365419d90aa59ca0b8c0df0b05053615988af186d0136000801b0206077c19285a304b61ba42aa835b2c7e)) (q (ReplayFast.packedGroup 6 0x13f40198a39271e4d8c62983c904de4d0c24b87bd0e4248cc02f82868067003c06a85310066003c27e82af006a05dc34e8c5d09da01dcb3d83b908ca00dc0f14077800206f40d99462806b14c436e8115006a05740be8c0718ba03dc8c94035801e14c406a8033915623041e48c5300f213b462e400f874a003c3378a39006605f493f40338a621b7406a8c05180e2182007c00f033e28e2007c3a518ba09dc4b98c0509d203540498531089a495c3ec81610dba44bc07a80f311da1f7440491b50f661f6c3e584b111c2237c0608dd104b606bc04d809d00be314c37786eb0dee003c3d087950eae00cc2e185bf28aa0f64207834b069a58cc9ec8c3d006a17f42be94c108fa318c1b884ad078500d63eb877b0fb61f2c47088df0a621aac35485d708fe0ba439d8c6304aa0dc425692fd17a900ce92b87d90f664cb42ea83d90821008e2ed88b8801b0e2403d8033001a031402f8443090650d40dd925504ee3ebc0448f67092a1e543ce87f10eca1e0c01180350d0e4b4c7d080031da63bcc7788ed90b620b84a4c85f3019e0964612824d0612183c74440359ece06ec7d785591bee061c6a38ed31db20364775402380be120c13b8023205a4b44080400d80661564221802300f603140728299006a16148f6891709be4b3409193772536081495e80b72cf6003410d80051a8d00d601980e5053201ec2218917006a37ac03b80b103ce036c04683370d661de405393ab050606ec01180f90066039414c8023006a01ec1ba83e90a160902058c0b100be159c1f8825301d2432c09040e98dae0cec32a8dbc81cb50d401940c59c0200ca058c0331c0200cc01a80b1088601ec92a8deb00ee0a0c9d581e701b603145388643199d0316072803324aa01ec2218917006a37ac058807703ce036c04683c9010a0a0c11f80fb122606ec2ac80c50a7a185c0ba84491d9a08540f140e5816200cc22181e7066e1acc358925500f6245c01a8deb00ee036c04693ab050614241f18296818b00cc22180b127565b2205fc4f902620c2c52c40b1806600d43cf8559088602c43519377130e18ac00293c2816f0faca5340b1816201ec01190ae816300cc221807b050600d492a8deb0f3e008c042855904a606ec19a92af002e17ac537861721c23a1410a83228113120c7d78f67092a4c02019c0b1011200cc03d8deb0332008c02f8389016e5af42cc8fc50006595c01880a504e2298c04886411d160d5426a901f0f2a1d8ca9e40b781620224019807b0332000c011805f02f20ef41b3965704e2298c2178cb4806702dc0a4803514a60c7c00080890162031405f807b0332000c12982ef045a4384019859118ba33249bf8a628067000c44780851592277c36b857f062200cc8be90eb1e0e40343c385f302d21d62062c0b700f6072c299803514a6008c1b99279018a03940388427294d0396062807b016e000415d80b106e649e434e84d52a821232062c0b700f60dcc93c80ab00020224058823f066612ec34c866301d212da05bc0bf039614cc01a814900ee04dc29b80e51dde00048fd807b0046294c21382dd0a2a0ef2044c0b1004600d403d85e9108202240e580010a6614dc03b8199026e052407281bf1dde0314229845928a2007c1d6823f0a120cbc05b40c5816201ec01196f31082187c0448001006a072c29b81990a6601dc09b814901ca3bbc5cb80c5003e042416c87d5024d042603d88410bd206641d6833311ea4242062c035115202fc1294089816201ec044802300be12544208d41057a02fc48a408980f6066403b80b1006a37ac01188410c3e5bcc68d874f018a07cc8fd808926ed031631982531082346c10289170bd207d414d86a303125b6c25a850e8163050c09e810300ee037c011803500f635fc09c8645266e044c9a6881f018a037429985351dde4b340588109047e383448a83f707e632e48ef854520ed042640f8471080102c606f8143259a040c01a811301ba01dc32280c500f604f401180b127560cdc357810909a61422058c07b122a32e477380b0827301dc01a814300f604e41298d350f5a05ec081814b0a0e297c8bb414b80ee1fbc011841882430484555413980ee1fbc03d80df006a35fc0a1813d0206008c9d586b70d5e042420c91088213008c01a84d1083a20b4348819308ae2f9c87b40cb832e2a82044c6b106e64a0439c407b829e02241db807b0706094c9d5808725bd01ee065814b00ee04e403d84ad028a02241db8e010832107c1188751000a0714b3d82a50a11032e0a58139095a05140a78089076e0eec1c48419083e1d440e2967b01963f1405290a12df604245ed90e482134aec7c74089829e00c41db80a507120804129822d0112427c37f87950fe2095a044c3b10402094c9f583b70776125c044807b027201dc08481e105ea0d5a084d521179a103408484068113099c1d8820104a64fac1db849700be08ac01880a5220e102c044917d000a524a133c3b7028a10d212bd467200108069d582008457160c1bf8dbd15c908061db8145090107a60438252838b12f4a2f95cd0a82334a0e1c157021e236a0dcc431091d063e6498291031d069612b8236831f0aac0b78c932ac21f8c3c886dd03b62b8c9cb8dc9031e2d0a021c6dd2dc21f7440491b50fae1dec91c87e302c613740ed85db11da027c228823724b6) (q (ReplayFast.packedGroup 6 0x3bc021852713b1011e02189d903be03bc035835f24e21f6c3e580bb0202186ca1392f7023e094c05191d51c6d010e035835f0176076c08080850dae060402386c7164e010c5668677019a0e9406784fd158e4f0c34e80a10bb201e494e862707920d9cac99478819b06041fa803081470404b4293eb1bde0d9c2444043808e2ad4035835f24e21f5c3e693710792198405d82ff0fba20240808389010a1b5c43d887d01e6010c53c80a308662b2456380fd087e54d41e887b8814721ec035810107120d7c43e8047156a49c43eb87cd26e219840b087d90e5a021436b966b01d206441e78029013a0344382404780d60d7c93887dd101246d43ec872d02020e2404286d710f621f436a897314f22b340798163008e2b1412d966b01d20644563809d031600a4334866d06fa161ca32404780d60d7c04280f312e62b3493887dd101221ec43e83f9008e1aa433286690cda0df43dc9330808f01ac1af808501e625cc566887d10f61b5453c92710fba20248da81db02020e2436b88fd1a760f242198ac70142176494e80a3281248cc1e983d1008e161c048844728ad02ee035835f03b604041c480850dae21ec43e80cd156a25cc566811b24e21f5c3ec872d0242276435e8163032a024404780091cce36ac05d412180d60d7c08d92710fb2200c0668ab512e62b349e58ad309c22b2208dc0cd156a25cc56684dd09b627649e58ad2819b046c4ec810900d6021436b835f023627640b0831303b604041c4887b10fa49c4399934b0fae024404780bb0012399a05dc0bb0df6033472b411b820205641af81db0202021415d95ed159604562568198821313b45644101810a0d7c0358ac308ca12acb4140fb86e203aa07cc52d000613ec6b6852e819709ec06540f59c1a1212069c0090411032e15e8052818b4c7ca49929b042102f6216844e817318ec24e85dc811b4f243ec880309e6023203ac2c10171014e02983a7018a094c02980d3019601d405e93ab05b22da43ad8a96817b02f40298bb08197031402980ae817b031402980af010e02f406985db13a6032c406886d00e902f60ed80d300a61b7405e93c881971f7c9e480ca818b08fc06240cb80a62802062c11503b601d406980530dba0be454b408d8cce0bfc93d405380a6023408a80c5106a0aec004826a80a7014c0468115018a034c11381dd24ae1f8c3c8885d2816274a046c08d00a6021c11f89e8818b014c26a84eb09d2135c06280fb01e9031606584d709d213ac02980d3022a03141138a032bf622bc4b9940b164d03160698115115a1f8c3c881dd09aa03e45d183a1175603141e483db04de2e9a07cc11500ea4f0c34e9495163e0aec08193770c362f32046c053011a135427484d702a603e407dc71d0cee2e749df8a0281f3054c04684eb00a603d65d18a091d762eaa065c4a700e90236116825300a602340438226811b034c36e81db24e24e5c04389d280a7014c03a406180c2123a029c1d701a613b492b87dd1012014c1cf8513144e023408a405381a613b407984a700a6032c2c3968281e715fc2eb903a80a7075c06984ed24ae03e443a88730fb2200c0c0820f00a62a3411f8ecf14e5032e0eb80d309da495c07983f901ea03e443a88730196129c3ee8809236a1f5c3e687b524722a84b41857101f604042e787f910021bb48e7876902362a54084825306420b4208dc1d704de367c9199409080a510c06d84e2821302d42f693572d0a1e8c54d8a9907923d32080c0d324ae1f7440486dd2caa17ec22f8a730ba602d48be87a3002245d207dc0d30dba17542fd85b10b5a16bc92d826f11fa29cc54a9357153503e62538aa501a503d625381d701a613b492b87dd10121f6c40a80f505420e7a07ac0d303ae032c25383b30b222a2c06984a703ae0ecc2c880f509da495c3eb92390fb620548df86370d56048c16c82b703ee08fc2b28a7281eb129c583811481e7129c0798115160e03cc07a84a709da0454a0582bb0302034c36e9521122a0a541cf812324fe024cb3581b3027606b2079c0f501e60aec9d540f3894e075c06980f9045203cc1d940f9894e13b40eb818101a608fc2c98591034103d60c084ed0a1e18bc8bb40f38b222a4a072c63d058e164490640db8b5a199433491f88197036c14e84a703ae034c27692570fb6205411f80e501964eac15d80b881cb18f414e81d701a613b492b87d910064a7c10782c707fe2a34539887310ea3b3a06dc4a7022a0b1458340d9895a594a067c0cf09fa4b2a069c0750db2036408a824700d6021c0f38557047e152404f8a6901b6148437293ab05b236441bc80d30aca03a411985b301c903a6049839681cb091c0168fe523e60d3c01782d481a7036408a8075010e155c3b087df01a5036e12380d9022a08fc2a4809f010e155c9e4887f27321f5c2a884ef0f9a25cc25f926926be0f2420c40d980ea03643f187911b9201aa06cc075115a129c00140d39242000a062c4ff02e603140d140cf87b6230434b84fd299605dc1c0946e818b13341b0841c816f049406940b18bb221b4685880504262242053d4f90945023611f831881130dc42654009801a002203bd0e100363dca01ac595002500ce03a82fb1835001e3a180070c45003e29886dd001e31b408d8a39279213cc3ec880312e630145379310801f113406a8531001e) (ReplayFast.packedGroup 6 0x1532021c38900a2021401b8043057608fc0698085001e0b0ca05803f03ee003c13480852a9257ec3ed874900b204446fd842280b301a410f4051847e1132021c345047e003a01fc00f0336014c15d80ba804701a49fc401daaea00b2000c00100a5003e05c86dd01360074011800f11be238406a844d18ba319c26b92710fae4e5c3da87cd167600fc2c485810086048c0288c6325b210ec24c8c0503560d9c02c8c53016a1a7c67f83c91e9a28e202cc43b09ae49c43ee91b500c220243eb87cd0f6a1b74919940900f20f2ca9a80650106036c27184b902ce53ba028c0d5095a036497e951b18a5010e00e80b90136008c62e844d0dba03540078c6709ae49c49cb8b3b007e16042c487dd10121f5c3da87db0f96238446f8bd5062a01446318125095a010c62985d91b3e0f2c1b384932a6a036c2ba404381f6026a01fc0d5001e319c26b92710fba20243eb87cd0fb61f2c6b8837d18a602d401f8bd50086318c028c49905c5010e5dd808900a210e423b403f801e319c09180d918c64b642718c0519fe28e2011c0b9013600742c8802304ba129c075883b00861f6c3ee8815101203e402c80f1007e2d3c25380e503ca164436e86ab0bb2197c16482cd01b2014c0768dfb013903e625385c508d6195a078c023003a02e412e84a701d620ec3ed88150b2219bc77196110d56195a075c4eb09da135c02c81d90cde00fa021c0b9074a010c16485d904ba129c00e8591169d010e12e84a7013603ac07d825306ce03b49ab803f06b6135c8804023817200742c88043074a03c40848a3101f2317c27993c9004635c43eb80af18961f34219935707924d7c62c40f9817200742c8809b01f2125c2508c57024a03ec62580a11ae248ac26a8367071503e60ed85912d120ecc50f8d990fae0b347428c4b015e1f340298dfb019e10cc60093b901f104262c8810081e30e942c880f10203129cb4140f183be040c0ed86dd0c364bdc62f8c0101e2147c6b887d7272e312c3e680af08664d5c07cc3c926e23162078c4d509b64e8c62c404387f2010c2748e29188613c43378a30808702e400e85911ed6010c00e80b903b603cc05c801d1ba2017c36e82bb059a014c07c8aa5092e129c0ab80f1146103e615d8dec81e71644a7986ab05d503c607781ac819b076c1a840b9819a02e429c81150135033605c85390496076c06693cb0cde03e2066c53109f618ec05c85390006092c0ed809b09ca4a7c08181df0576159cb28812300f6055205cc0030a621b6404d801d0172014c06684fb01e2159c07984e510fe494429789110a5903ce00e809b0a621b6400180cd01e2159c07980b900a6092c25395610fba46d40ed8dfb01f2092c91992050a86033c1d240f381e213ec31d800309da092c0ed8219240503c627d800309da092c0ed810a819b007404d85310db202e402984ed0496129cab087d70f9a1ed43bd84ad019a0aec2b3953f2aba04b48f680d925fa478c297822d049e150c1b384390cc2028421284290d52439c07485b4819b026c2568531094e0f7205cc4ed0496129cab087db102a1f1c0ed82cd01ee57b4239865b09f610e431b96d88147129ca8b8920813b482c19c409b813a028c0ed809b00a60074166846501720b34255957d2ac102e605c816e813b028c2328037003a14c40078c3d18ce01a404e83a509b200b48bc840b1ba1027661e84650146026c029801d03b614c436e8d0d00d259fc59d8c530bda02d404e81df020600dc30d92f7039a438204ecc53001e319c29886dd03b6237c51c8fed2dc259ac47d8dd120763dac3ed87d9013a024435485d50f4a1cb469d88fd0792070421b80f108820d9c18384b30745026e0518465003a033477180f30a62003c46f8c3d14721b74b3f8d0d18ce3fb40348b3b18a65b8447d8dd120763dacb3585ed016a1f6c04e809b01221aa43d28d3b11fa0f240e083d5086e11048e783670f2a202c1d140f3819a3b8c051846501e62dc40b783b31b3206c459a40f38146007403480371a6e12ac1b395610fb61e9423d956281a3027c53440cd8146076c23280bb0576012c0b78c3d01732dc41d940a388ca0ac406a80a30172012c05dc0091bd902e612582b109563b8c81b86ab10c5028e06a82b10496119401b801d00a60b3405180d500a60b34158804b2139028e7718220808f00241e34043881600b200ec01d09aa04241c889d8803b01ac1af92710fae1f3402189d9008e00741a493cb02062ad430d8ac50cde2b34ad89370803b010c4ec810300d62b4c023801d01462b1200ec35f00d600741e48079158e2b4c02189d924e21f5c3e687db0f960404042812901d62b341b880b915910076569804313b201ac1af92710fae1f343ed87cb0202021405d8acd019a509c08f8ac9003a02e605c8aca819b010c08189d88177010c4ec80bb074a13fc20d40bb95a601ac1af81db0b8a25cc55a86670d1d028e2e28f8c808f010c4ec806b06be49c43ee88090fae1ed40778047158e01e41e480bb15a6295c035835f24e2010c0238ac700f2028405187dd236a076c080838911e502ee1af806b0c364d8c56283cb1599011e051836700862764035835f24e21f5c3e6804704a64f2c34f8ab507924dc43378acc814703bc02189d900d60d7c93887d70f9a1ed46cf8ac7008e094c9e58ab52b8224345664047808e)))) (q (q (ReplayFast.packedGroup 6 0x4c7c01e8b41009209fa01ed60d252a00f474190c90432118a041cb55010642d2044c25303ce048c03f83370d620ad4004828d0fcd01fe03f80090fcd01fe01a920709be021c2ae4075844a2cca01dc013169202bc27b859102020b2a009c253015e021c4e8839503b601ac36e84ed0a3e1f7c009930b010a2a24253808d05e229dcb4185f3036a29d41c2866512e62a0a009c39500d6076c36e808713a213b428f87db102a1f1c02980f7035a024c048808f04f20214253968300ea11d4009858714ea0d2c1a9896f25be2a243178a7f1e760c1c87b81c704dd007e2a9856114aa2e341da83ab287a022498e9153003e5014934401fa87a2e341da8a550aa6158410e855f263a4b8c9358479011200ec0dd83ab0696007c03f93ab11ee4c341b283e30d22462c01686c2811329545c683b50e7d01fe1f2825280f3000c6cc8272803b01e400e8065028a00d424b8103021e041c8848507261625cc12988a9132a511424d9107229e4c1412f4079803a00d402a930b2211015626a849700fd00760328145006a125c081814700aa00e492a80df03e6041c03c8069036e26540448509098a0072044c4d5261601fe699800e80f3010c01a8107028204d40f980df24aa00e402a8147020601940a2826100f2025c96688a500fe135428489730806022204bc01909aa53740db8933112e14244b984c1098a100c3538b370113003c11f83370d9a020e04180bf058e14440bf830b1425020e24b808305fe022416384c903da33249f28b5e8113133c5f7820727ca2cb2041c1d70a3a1f5c91c8083058e0d74591852501622f12041ca1916660d642a6935b243101e601a8107028207cc06f803900aa051c081814509aa125c07788d51afe01e40db8643132a1424045930b0d4e003c50682cf05860a4c5e4407fa61602ac21e407980aa051c0a28065041101a672c8fbb042e42e202ac043006a041c0878141026a051c032814501be01a420c83c101ae11bc46a84c300aa4c1c1404069806a010c0a3810303e6037c92a8583095a043c26a849706960ea4209898701c201a401890e504be2c244f38ab315f2082c0c18315023a02848f0406986960412032c14700bb163422580df006a07cc2c28039008606ec50d8389020e12b4963856b087a0a5c1fc802f80624914052802f06a61e6480f90e5012e45f2021c00b0086051c01a84970206050408781072616143c28483370d6608fc0b7805d05520acc121812f0b2203f414f89050e0101760c7816f0092021464293bb168101260b796830b220bf2021c4d5006a125c129800f036234ca01ac04900d201940a3805d008600d4299853b0a7a15e47d8863500a621bc8d2404980d201940df804902064844322805d008612b420c842d017a071426196ef047e43a48ef855a80d301940df804902064844322804300d212b46fa842d28a60e1a034c065020619140218069085a514cb57406980ca06fc0818df5009101960a0810315b50126081805d008605140298147028201941d7841f106602b40188049060206341d28e8f213645cc9d5821914390126024944080cb017420f88330206051c02980ad0232002c27690df299e0c1c9d5818e80bb14ac021c145008649a498b83c080b3003c0cd8344808705940218141028e012608192110072037c56d8d7f04723bbc84992f88087012406f931700b2051c0a28103259a094c9d589131492010c6df4059a62e05140a3823f259a040c01c805905da52940df80dd00b9016602980c910e2010e71690e0806b0db4ace40238532014a005c0230016003c01a82cf24bd00d6005800f00863b8c011803500d6016403286ab0ca65842032c0351dc612ac81b4059871a0b5a028c053025602aca5e88bc8017008c0218051001601ac01a84ab04425a0c0eb836e80a3002c0218023006a01448a081d70442000a028c23f00a2146406881d480a308840d481db063a176c0d3915f014e05fc0fb970300fd002e1c482bb0042008c02882cd00a6016400482bb071212bc005828d23d9002e15d8389006e08fc5c68209001609f202cc05100120aec0f38389006e1f9c956823f12760822028c3890576010c01180212756125c832823f006a01ac5a796830bb60e52021c0870712040c025800905c9008e01180590086125c1c4804b016e0722021c023008609a4028404380b2010c01184970712072409280652c56187c24894b10ba21b0432380f480cb0e2401b90e080c329bc4b98dfb199e20d450682c3060a2fe202cc23f0087008c1298087010a010c02c8529021a13e403481d3013e030c38b91b524721f7428f82230d4a4eac2b282d903f2140202cc043010a09a436e84a500b204c44fa81db2cfd0166030903a808702140218051894a000a021c6dd094a145c02181312cfe27d2021c6dd09aa137427980432cfe02ba021c1ed007f0fbc38e4023810a0e2401b803f04a6010c134805100b20194042804304d240ec0eb851b0d52174c2ed8b4d0fae1f7411787cd236a01a4011920508b60d9c5a48099086e0e641e4921f16b50196870804300b20614276961100c3176c0574059826236644fa4051807e07a2021c529021a027c03481db018646d43ee85970a361b9426a869b0cee141426c84dd09ea4efc27c403f810a010c11f800f068a502c16195fb007e140427c8dfb05ee) (ReplayFast.packedGroup 6 0xa2c02c833300aa0e24000827705b2009c037879f0ab218bc1698095047e00942bd86870026543c02b806b00e31064019406b9f9201ac732406f800201d402c802705b20a2c13b8035092e0154038836b107a08fc009842100de0c1c00180ab0975000e00180790b22332202cc00100ea125c02c407d81c61882019c277015a0bec01984e700fa1d6c5e14057a6e602a402b406f9cce01bc8704049a1c2383c0248e3924da3992038c12b284201c2040c2171c3d01c6733806f842e3f2a02fc00f04ee0c0c18095ab0ade0f5c62485911c1a53d452d405d85e61aec19a405580ba01d402f82bb00a901ae77c900923e5017602e805f851611a202ec071000201d40078277051600d424b82bb00be0c6c169805d07c222bc2b4405d9dda0174151405f84ee1a740958e9908c243fc6588002800b005c0598005118e099202ec8991ee5015e20b83fc80830c9ca768040808b094c00581b0807f08fc0094027847e00660438389002601ac00c86dd007e009c1b789e710b2215c4ea81db010a01144eb906505cd011631e81db0bb623c404f86dd062e199ca148e1123a616a441787170ebe161c2bf877d2e4e017c0614027803200fc00981d700d61b742ed8087062e021402b808700ba01ac2ed8389013e009c27993c9011a4cc46dc87630fae16f4048804500de48e4381907b0469009e03588ed013e07ac0eb86dd0bb60e2418b889d156618f40fe81fb01021f5c3ee92390ef61fa48da8809046a0df4b9380c32856161c013408180d64194938405d83ae01ac2ed838900ba027c2b2875d0ec248e43ba87df0e3e2014b4493c92e4e030c48d86550c9e227444d8ab3011e024415381b9022d017603586dd0bb60c5c02bc20b061e0ddc31e805d0fae50a43f4832d0cca25cc02b403f80d61b7400985db010e079c18b82d9010206d419b80850d6254cc0fb952d2b2600fc0eb808904160c3c196839b10f2199c31d92dc811301ac2ed85650ec21f7c9e48a3d161100fe03585db007d020616c807e807f0dbc4f08565269228f200cd3ab05b20aec042806b010e00641b7837703ae18f401f805d0fb6205413a84a7237d00fe26a84dd007d017692b806a80334eac16c82bb0b060214343806b010e004c04f870b00ba006419e8341067e21649c088ed1116221c067889309ba0e74b70405d80d607ac0f78877046e1ddcaff401980d64c2c9d582d90576160c04286e50026176c043801900ba0224040933109aa353a044c06b03b6027c04285db018211b46dc871f094e1354556871d0cc60e12040c3890102135438e869d0ce64f1c20f4081813e176c93894f30ec61f5c2a5857f24721dec02fc1a524b50176035811927062aa4253839324e10066029806b0bb60fe415c88ed29ca36e499886d513ae2754a26941680270064009403ba13200d47b3401984a600ec00c805d0a5208bc2e28329010e27d4136966b0126014c10c82db1de5017602e803b045d017601d825300ba4c2c029805f010e27d202fc03b0a521b7400c84f1012606b407b80ae80bb00ec5af404980123f2201dc0190102164402e832903b6012436b805f04a6021c01d89f7012613c40d680ef0fce2cb416380f28077094c040859100ba076c01d405d8032094c043805c8103006407f8253010e1464049804900be1b640ed84f101d2147c0d681af0fb603bc3ba87e70a1a18f4163830d014602ba024c2530032012407f86d9019a021c28c40498b22094c04380190092017618e81d72aa213c435592570fba20242fc85c505be4eac15d82ea80930064129808703b659ac19489f700774eac15d8415076500661298013010e006415d800b009200ec0a1814700ba01d614583c680bb2d044f68089228202ba01dc25300320b6c02982bb010e004c057805d0076125c04d80f71ee60bec16980750a4500ee00c828b04a6021c0f3801906660b6402e88511b22012401d8013000f214416d8b6d00160ccc0f380870012025416985591a9e20e435d84fd078e11540038081119d0176057825300320b6c02982d900ba02749008f9505160da41c7409d8516210202ec0190516004c00c814f015e012412982db00a6002c19982d903ce021c01d83fb107a35040958089095a017429e85370b1e073c96f4089968216440b7405d88a64a24505869725be1112024c25300320b6c029833305b2021c01d801f037609242258049028e12b405792c70ad6294c20c841f298e22f400a84c706c50126004844b0376007c12981e700924db441c8b4b015d012600c825305b64c5a00cc25303ce00ec024801f011200dc02e8009038648bc00c83df1231017612981e7066e1abc024844b006e00ec03d805d0fce026202ec01f00ba107a04cc1bb01964a2c95682f317a1022602481bb04a6079c03f8089006a032c004815108965362044c00900924c5c0ab40498112012404c82530042003493483c68133027424b805304a64eac04380130016026204ec03504a64eac0f3801300f618bc95680af019624ec90092691ad502665928b41168627b415f956a8093002402482532756021c01d801303e2382c04c93f302ae352445f84970c86026c2848e2118662f5c10c8f768137146418e8aa513e9026692a809780d238d410c82131fed012612981e7001602249d58013285a083449d853d24d64ab424b801d015e)) (q (ReplayFast.packedGroup 5 0x14a018c22d127500b69858052805708f40094029851a014a013c1f300a5006e0838052802f043c0294005803600140088052800b001c013807b04d6125c00d81f304a63cc40028135003a037c14c89950d3a005c48193bd0116501200bc00f1fa63a1401692e4800b001c013807b04a63cc400781f304d6125c00d92ad000a0cd4429805d033a3f4c74292e5002e00a2002c02b004e01ec00392ad04a63cc40f881f304d612b400d823b1bc637ec091820308ba1a8c2a38005006200a436f84b510660f9cacc403184c239b4574402d801e3f4c18292c9059e0182015c02700f6001c95682531e6207c40f9826b092e006c1a58afb006200b401581230d4658bc002c2030312032c00280c48057003c2c18ee31fa63a1427695fb030e1f12013c027008d00a600784030d8d009e003800924d6055c1a5828324d2495414682ed04be439401686c68037006c0038389004e125c01d926903fd009e00683c724d2006e00d8047092e0d140074005800a086a00dc34b0036009c24b8007003a49542c5869d005a420a013c007001a49ac98e801b020e043c135825315f649541468f5105da0f14013833500d202ac363815a804f016c122401b800e0d2c57d83f9001a39647b3802902ae428416988ef03a241bc84f802b205e51cc80040118336003a003c0090016009c043800104ee009c16c83fb00720a2c1998025047e004c00380351a9e01dc00d801101ce013c02b807080370b6413b80ab297a01447bc84bb009e006c0408f4a800f009c000827705b20fec01c8687004a0a2c0b78333000e03bc0999255249a42141b994bd0a6e4a9c2488033009e072474080410aee164417d8c0e8083127c8938e9b2c7a408a019d0e102be15ca003c027047e004c000827705b20fec01c828b004a0ccc198883924ea4db493f807d00ee013c6a780410022015c0038032808307247ca403980020094013827700aa00e401a862f0082531c00d8a4921c100e60138851004e00040128331051609dc16c83fb0092493401c8537051205c408983cd149205aa024c2d9031e09dc15d883924ea4db4025807d05da5bcc5079583177e012202ac2770c5e09440c7404b84ee2b54183812f1482076caf64027804e012c0128001057605bc0818277001e018c24b80c721c20c0c0c7861b029a0d1c95540418c5e3e3a013c00b004e04fc00082770c8a03bc012804124aa00e406f8adb04a60b741b984a8808309dc84082bb050a1dc4007878b0081009e005802500020aec0078ee304ee009c93a8497018e4384af48b16804f09dc013927f019201da013c00f2102063c870937f0aed00960048059010e) (q (ReplayFast.packedGroup 4 0x240018001001601149d58021031e26f492a804304a1001613082fd21c1000e00380370003002400281bb0026000401d80048003003401f8001000a007c1c480190b1a005c0174001800a007c000800d007e16642b6844b00264eac00d92e300324a241df849700ca162c5108002802f485c109859c80270014225800d000200140f387e7066e1abc04c400d801a0014000858d002600ec2b581531a9200aa009c001000a16342b5833502a6011a000c0052d560004b3b856b002a0014009807300da5502009c005009a000400282bb29660c94225858d0aaa59dc2b59051002a054c19a8a9f037e49fc4b980130a121a4486f400580a2040c004800500a200d4027400580a2008c0028025007e006404b8005004a079c19b86b30d621b3401f80192c1a014400b801b005a014c0138029122600cc7b680310a7a49ac94a8497003a01541ba803d00920104279800280ab4c341f6816d0432098a029c005007e00940f383370d620064028802d005200cc7b680310a7a49ac24b801d0b1600f400140518012001401281e7007e59449568031000a00fc1048018809f35441e3401380be004a00cc22d0031012e13b822d00fd01261168082806b09dc01a4045808a014a023c0131e62014a020c22d084100ee13b9316807309dcb404033a296) (ReplayFast.packedGroup 2 0x1600040048003000a001c9d58021031e26f492a80430b15001e00080370012000c1358005001e42742bb8db30ae500160048003000209ac003800d001600449d5803f0096001401c82cd116100362aa81bb290e019cb3b803b1b62032c00a8dca800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33036 : (runProg 6 (evenMask 217) (s33036,get4 s33036 0) p33036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h58 h76 h82 h84 h86 h88 h104 h106 h124
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R (R (R Z7427 u40 40) u85 85) u104 104),(R u1 Z3 1)⟩,⟨Z941,(R Z5108 u106 106),Z941,Z941⟩,⟨Z1932,(R Z5656 u106 106),Z1932,Z1932⟩,⟨(R u88 Z2892 88),(R Z6700 u58 58),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4213 u84 84),Z7647,(R u1 Z200 1)⟩,⟨(R (R Z1310 u18 18) u58 58),(R (R Z5215 u84 84) u106 106),(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨(R Z2214 u47 47),(R Z5769 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3165 127),(R Z6846 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,Z4640,(R (R Z7734 u40 40) u104 104),Z484⟩,⟨Z1512,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1512,Z1512⟩,⟨Z2384,(R Z6050 u70 70),Z2384,Z2384⟩,⟨Z3341,(R (R Z6988 u70 70) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z671,(R Z4836 u124 124),(R Z7836 u58 58),Z671⟩,⟨Z1813,Z5533,Z1813,Z1813⟩,⟨Z2654,Z6410,Z2654,Z2654⟩,⟨Z3602,(R (R Z7145 u40 40) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7478 u58 58) u85 85),(R u65 Z32 65)⟩,⟨(R Z995 u24 24),Z5129,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1977,(R Z5685 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6737 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4316,(R (R (R Z7672 u40 40) u58 58) u104 104),(R u15 Z309 15)⟩,⟨Z1356,(R Z5234 u84 84),Z1356,Z1356⟩,⟨(R u48 Z2248 48),(R (R Z5800 u106 106) u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3232 63),Z6878,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4724 u124 124),(R Z7757 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1606,Z5430,Z1606,Z1606⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6108,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3399,(R (R Z7014 u70 70) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4857 u124 124),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1840 u40 40),(R Z5557 u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6486 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3644,(R Z7295 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3984 u84 84),(R Z7596 u58 58),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5151,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2090,(R Z5718 u106 106),Z2090,Z2090⟩,⟨(R u63 Z3037 63),(R Z6790 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4416 u124 124),(R (R (R Z7690 u40 40) u94 94) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1398,(R Z5257 u84 84),Z1398,Z1398⟩,⟨Z2328,(R Z5844 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R (R Z6900 u58 58) u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4771 u84 84),Z7783,(R u76 Z604 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5471 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6164 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R (R Z7032 u70 70) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z749 79),(R Z4886 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1867 u104 104),Z5587,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2764,(R (R Z6544 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3704,(R Z7347 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z147,Z4140,Z7623,Z147⟩,⟨Z1262,(R Z5175 u106 106),Z1262,Z1262⟩,⟨Z2140,Z5740,Z2140,Z2140⟩,⟨(R Z3097 u58 58),(R Z6827 u118 118),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4547 u124 124),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5275 u84 84) u124 124),Z1452,Z1452⟩,⟨Z2354,Z5980,Z2354,Z2354⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6966 u70 70),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4810,(R (R Z7817 u58 58) u118 118),(R u15 Z621 15)⟩,⟨Z1761,Z5509,Z1761,Z1761⟩,⟨(R u49 Z2597 49),(R Z6298 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,(R Z7106 u58 58),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z786 79),(R Z5067 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1905,Z5617,Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R Z6628 u58 58),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3763,(R (R Z7378 u40 40) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R (R Z7436 u85 85) u94 94),(R u1 Z8 1)⟩,⟨Z963,Z5114,Z963,Z963⟩,⟨Z1942,Z5663,Z1942,Z1942⟩,⟨(R u49 Z2926 49),(R Z6713 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4220 u84 84),(R Z7651 u58 58),(R u65 Z233 65)⟩,⟨Z1317,(R Z5221 u84 84),Z1317,Z1317⟩,⟨Z2229,(R Z5777 u124 124),Z2229,Z2229⟩,⟨Z3186,Z6853,Z3186,Z3186⟩⟩,⟨⟨Z491,(R Z4661 u106 106),Z7742,Z491⟩,⟨(R Z1522 u22 22),(R Z5302 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6058 u70 70) u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3355,(R Z6993 u70 70),Z3355,Z3355⟩⟩,⟨⟨Z689,Z4840,(R Z7844 u118 118),Z689⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨Z2660,Z6428,Z2660,Z2660⟩,⟨Z3615,(R (R Z7154 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R (R Z7487 u58 58) u85 85),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),Z5137,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5696 u124 124),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3009,(R Z6747 u58 58),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z334 79),(R Z4344 u106 106),Z7678,(R u79 Z334 79)⟩,⟨Z1369,(R Z5238 u84 84),Z1369,Z1369⟩,⟨Z2256,(R Z5809 u124 124),Z2256,Z2256⟩,⟨(R u63 Z3238 63),(R Z6882 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4755,(R Z7761 u118 118),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),Z5440,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),Z6122,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R (R (R Z7018 u40 40) u70 70) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),(R Z4861 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1846,(R Z5566 u106 106),Z1846,Z1846⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6496 u94 94),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3661,(R (R Z7325 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,Z7606,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5156,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2107,Z5724,Z2107,Z2107⟩,⟨(R u127 Z3062 127),Z6809,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4452,(R Z7694 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1405,(R (R Z5261 u84 84) u106 106),Z1405,Z1405⟩,⟨Z2339,(R (R Z5852 u106 106) u124 124),Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z6924 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4775 u84 84),(R (R Z7796 u58 58) u118 118),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5479 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6244,Z2541,Z2541⟩,⟨Z3510,(R (R (R Z7036 u58 58) u70 70) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z753 79),Z4895,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,(R Z5596 u124 124),Z1871,Z1871⟩,⟨(R Z2775 u22 22),(R Z6566 u58 58),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3718,(R (R Z7351 u94 94) u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z160,(R Z4164 u106 106),(R Z7629 u58 58),Z160⟩,⟨Z1268,(R Z5185 u124 124),Z1268,Z1268⟩,⟨Z2147,(R Z5750 u124 124),Z2147,Z2147⟩,⟨(R u63 Z3136 63),(R Z6834 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4560,(R Z7719 u94 94),(R u65 Z450 65)⟩,⟨Z1473,(R Z5279 u84 84),Z1473,Z1473⟩,⟨(R u48 Z2359 48),Z5992,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R (R Z6975 u40 40) u70 70) u104 104),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z633 15),Z4816,(R (R (R Z7822 u40 40) u58 58) u104 104),(R u15 Z633 15)⟩,⟨Z1774,(R Z5514 u106 106),Z1774,Z1774⟩,⟨(R u113 Z2621 113),(R (R Z6308 u85 85) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,Z7112,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z792 79),Z5088,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1912,(R Z5630 u124 124),Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3769,(R Z7387 u58 58),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z7452 u58 58) u85 85),(R u65 Z19 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5118,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1948 u40 40),Z5671,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6721 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,(R Z4232 u84 84),Z7662,Z258⟩,⟨Z1324,(R Z5225 u84 84),Z1324,Z1324⟩,⟨Z2238,Z5787,Z2238,Z2238⟩,⟨(R Z3200 u58 58),(R (R Z6866 u40 40) u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z502,(R Z4672 u106 106),(R Z7747 u58 58),Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z6998 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z693,Z4848,(R (R Z7848 u58 58) u118 118),Z693⟩,⟨Z1826,Z5542,Z1826,Z1826⟩,⟨Z2665,(R Z6444 u118 118),Z2665,Z2665⟩,⟨Z3619,(R Z7162 u58 58),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,Z7574,(R u1 Z44 1)⟩,⟨Z1142,(R Z5141 u106 106),Z1142,Z1142⟩,⟨(R Z2025 u104 104),(R Z5707 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),Z6775,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4368,Z7682,(R u79 Z343 79)⟩,⟨Z1388,(R (R Z5245 u84 84) u124 124),Z1388,Z1388⟩,⟨Z2295,(R Z5818 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z6889 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4759,(R Z7765 u58 58),(R u76 Z593 76)⟩,⟨(R u88 Z1649 88),Z5451,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2524 49),Z6132,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7023 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4867,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1853,(R Z5571 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2707 49),(R Z6512 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,Z7333,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),(R (R Z7613 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1236,Z5160,Z1236,Z1236⟩,⟨Z2125,Z5729,Z2125,Z2125⟩,⟨Z3080,(R Z6816 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),(R Z4488 u106 106),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u1 Z415 1)⟩,⟨(R Z1415 u12 12),(R (R Z5266 u84 84) u124 124),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2345,(R Z5872 u124 124),Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4781 u84 84),(R (R (R Z7802 u40 40) u58 58) u104 104),(R u76 Z612 76)⟩,⟨Z1734,(R Z5489 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2569 113),Z6260,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3519,(R Z7067 u58 58),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z5058 u84 84),Z758,Z758⟩,⟨Z1885,(R Z5601 u106 106),Z1885,Z1885⟩,⟨(R Z2779 u22 22),Z6584,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3738,Z7357,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4188,(R Z7639 u94 94),(R Z167 u12 12)⟩,⟨(R Z1285 u81 81),(R Z5192 u124 124),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2157 u58 58),(R Z5754 u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u63 Z3140 63),(R (R Z6838 u58 58) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z465,Z4600,(R (R Z7726 u58 58) u94 94),Z465⟩,⟨(R Z1496 u94 94),(R Z5284 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2363 48),Z6008,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R Z6979 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),Z4823,(R (R (R Z7826 u40 40) u58 58) u104 104),(R u79 Z647 79)⟩,⟨Z1796,Z5521,Z1796,Z1796⟩,⟨(R u113 Z2632 113),(R Z6328 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R Z7117 u58 58),Z3566,Z3566⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5095 u106 106),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1919,Z5640,Z1919,Z1919⟩,⟨Z2859,(R (R (R Z6649 u40 40) u58 58) u104 104),Z2859,Z2859⟩,⟨Z3794,Z7392,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R (R (R Z7469 u40 40) u85 85) u104 104),(R u65 Z24 65)⟩,⟨Z990,(R Z5125 u124 124),Z990,Z990⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5677,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z6728 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R (R Z4247 u84 84) u124 124),(R (R Z7668 u40 40) u104 104),Z300⟩,⟨(R u82 Z1334 82),(R Z5229 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u48 Z2243 48),(R Z5794 u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6873 u58 58),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z4692,(R (R Z7751 u40 40) u104 104),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5422,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6090 u70 70),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3393,(R (R Z7008 u58 58) u70 70),Z3393,Z3393⟩⟩,⟨⟨Z710,(R Z4852 u106 106),(R (R Z7852 u58 58) u118 118),Z710⟩,⟨Z1833,Z5550,Z1833,Z1833⟩,⟨Z2671,Z6454,Z2671,Z2671⟩,⟨Z3635,(R Z7169 u58 58),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3938,(R (R Z7590 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 Z1161 88),(R Z5146 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R u63 Z3023 63),(R (R Z6782 u85 85) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4396 u106 106),(R Z7686 u58 58),Z353⟩,⟨Z1393,(R Z5249 u84 84),Z1393,Z1393⟩,⟨(R Z2318 u47 47),(R Z5838 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4766 u124 124),(R (R Z7777 u40 40) u104 104),(R u76 Z600 76)⟩,⟨Z1659,(R Z5457 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z7028 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),Z4871,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1860,Z5580,Z1860,Z1860⟩,⟨(R u113 Z2743 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R Z7341 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4123 u84 84),(R (R (R Z7617 u40 40) u58 58) u104 104),(R u65 Z129 65)⟩,⟨Z1256,(R Z5170 u124 124),Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R Z5733 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3093 u58 58),(R (R Z6822 u40 40) u104 104),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4528 u106 106),(R (R Z7710 u94 94) u118 118),(R u1 Z426 1)⟩,⟨(R u76 Z1426 76),(R (R Z5270 u84 84) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2350 48),Z5960,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6959 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4803,(R Z7810 u118 118),(R u76 Z616 76)⟩,⟨Z1750,(R Z5497 u124 124),Z1750,Z1750⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6280,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3525,(R Z7079 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z766 15),(R Z5062 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z5608,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3759,Z7365,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4204 u84 84),Z7643,(R u76 Z178 76)⟩,⟨Z1289,(R Z5211 u84 84),Z1289,Z1289⟩,⟨Z2191,(R Z5759 u124 124),Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z6842,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4620,(R (R Z7730 u94 94) u118 118),(R Z480 u12 12)⟩,⟨Z1504,(R Z5291 u84 84),Z1504,Z1504⟩,⟨Z2367,(R Z6038 u70 70),Z2367,Z2367⟩,⟨Z3326,(R (R Z6984 u70 70) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),Z4827,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z658 79)⟩,⟨Z1800,Z5529,Z1800,Z1800⟩,⟨(R u113 Z2636 113),(R (R Z6348 u58 58) u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,(R (R Z7127 u58 58) u94 94),Z3587,Z3587⟩⟩,⟨⟨Z922,Z5103,Z922,Z922⟩,⟨Z1924,(R Z5652 u124 124),Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6672 u58 58),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3810,(R (R Z7412 u85 85) u94 94),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7429 u85 85),(R u1 Z4 1)⟩,⟨Z960,Z5110,Z960,Z960⟩,⟨Z1933,Z5660,Z1933,Z1933⟩,⟨(R u88 Z2903 88),(R Z6702 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4215 u84 84),Z7648,(R u1 Z201 1)⟩,⟨(R (R Z1313 u18 18) u58 58),(R Z5217 u84 84),(R (R Z1313 u18 18) u58 58),(R (R Z1313 u18 18) u58 58)⟩,⟨Z2217,(R Z5771 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z6847 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4648,Z7736,(R Z485 u12 12)⟩,⟨Z1513,(R (R Z5297 u84 84) u106 106),Z1513,Z1513⟩,⟨Z2394,(R Z6052 u70 70),Z2394,Z2394⟩,⟨Z3351,(R (R Z6989 u70 70) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4837,(R Z7839 u58 58),Z679⟩,⟨Z1814,Z5534,Z1814,Z1814⟩,⟨Z2655,Z6412,Z2655,Z2655⟩,⟨Z3604,Z7147,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3873,(R Z7480 u85 85),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5131 u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1989,(R Z5690 u106 106),Z1989,Z1989⟩,⟨(R u113 Z2958 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4320,Z7673,(R u15 Z320 15)⟩,⟨Z1363,(R Z5235 u84 84),Z1363,Z1363⟩,⟨Z2250,(R Z5801 u106 106),Z2250,Z2250⟩,⟨(R u63 Z3233 63),(R Z6879 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4751 u84 84),(R Z7758 u58 58),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1618,Z5431,Z1618,Z1618⟩,⟨(R u49 Z2509 49),(R Z6110 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R (R Z7015 u58 58) u70 70),Z3412,Z3412⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4858,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1841 u40 40),Z5558,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2696 u84 84),(R Z6490 u58 58),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3649,(R (R Z7296 u85 85) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R (R Z7598 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5152,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2096,Z5720,Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4436,(R Z7691 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1399,(R Z5258 u84 84),Z1399,Z1399⟩,⟨Z2329,(R Z5846 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R Z6920 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4772 u84 84),Z7788,(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5472,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6168 u58 58),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R (R Z7033 u58 58) u70 70),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4887 u106 106) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1868,Z5589,Z1868,Z1868⟩,⟨Z2765,Z6548,Z2765,Z2765⟩,⟨Z3707,(R Z7348 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z148,Z4148,(R Z7625 u118 118),Z148⟩,⟨Z1264,(R (R Z5176 u106 106) u124 124),Z1264,Z1264⟩,⟨Z2141,(R Z5741 u124 124),Z2141,Z2141⟩,⟨Z3124,(R Z6828 u58 58),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),(R Z4548 u124 124),(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R u65 Z446 65)⟩,⟨Z1456,(R Z5276 u84 84),Z1456,Z1456⟩,⟨Z2355,Z5982,Z2355,Z2355⟩,⟨(R u127 Z3292 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4811 u124 124),(R (R Z7818 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),Z5510,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2598 49),(R Z6300 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3543,(R Z7107 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z787 79),(R Z5070 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1906,(R Z5618 u106 106),Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3764,(R (R Z7380 u40 40) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),(R u1 Z9 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5115,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1943,(R Z5665 u106 106),Z1943,Z1943⟩,⟨(R u49 Z2927 49),(R Z6715 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4223 u84 84),(R (R Z7653 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1318,(R Z5222 u84 84),Z1318,Z1318⟩,⟨Z2235,Z5778,Z2235,Z2235⟩,⟨Z3192,(R Z6861 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u76 Z496 76),(R Z4663 u106 106),Z7743,(R u76 Z496 76)⟩,⟨(R Z1525 u22 22),(R Z5304 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2398 u112 112),(R Z6062 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3357,(R (R (R Z6994 u40 40) u70 70) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z690,(R Z4842 u106 106),(R Z7845 u58 58),Z690⟩,⟨Z1820,Z5539,Z1820,Z1820⟩,⟨Z2661,Z6430,Z2661,Z2661⟩,⟨Z3616,(R (R Z7155 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R (R (R Z7488 u58 58) u85 85) u118 118),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z5138,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,(R Z5700 u124 124),Z2015,Z2015⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6764 u85 85),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,Z7679,(R u79 Z335 79)⟩,⟨Z1370,(R Z5239 u84 84),Z1370,Z1370⟩,⟨(R u48 Z2259 48),Z5810,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3241 63),(R (R Z6883 u58 58) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4756,(R Z7762 u58 58),(R u79 Z555 79)⟩,⟨Z1629,(R Z5441 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6124,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R (R (R Z7019 u40 40) u70 70) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),Z4863,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1847,(R Z5567 u106 106),Z1847,Z1847⟩,⟨Z2700,(R (R (R Z6505 u40 40) u94 94) u104 104),Z2700,Z2700⟩,⟨Z3663,Z7328,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,Z7607,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5157,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2108,(R Z5725 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4460,(R (R Z7695 u94 94) u118 118),Z406⟩,⟨Z1407,(R Z5262 u84 84),Z1407,Z1407⟩,⟨Z2342,(R Z5860 u124 124),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4777 u84 84) u106 106),(R (R Z7798 u40 40) u104 104),(R u76 Z609 76)⟩,⟨Z1712,(R Z5481 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3512,Z7055,Z3512,Z3512⟩⟩,⟨⟨(R u79 Z754 79),(R Z4896 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,Z5598,Z1873,Z1873⟩,⟨(R Z2776 u22 22),(R Z6568 u58 58),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3719,(R (R Z7352 u58 58) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4168,(R Z7630 u118 118),(R Z163 u12 12)⟩,⟨Z1273,Z5186,Z1273,Z1273⟩,⟨Z2149,Z5751,Z2149,Z2149⟩,⟨(R u63 Z3137 63),(R Z6835 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4580,(R (R Z7722 u58 58) u94 94),(R u65 Z452 65)⟩,⟨Z1492,(R Z5280 u84 84),Z1492,Z1492⟩,⟨(R u48 Z2360 48),Z5996,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,(R Z6976 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),Z4817,(R (R Z7823 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1783,Z5518,Z1783,Z1783⟩,⟨(R u113 Z2622 113),(R Z6310 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3560,Z7113,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5090,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R Z5635 u106 106),Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R (R Z6642 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,Z7389,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R (R (R Z7454 u40 40) u85 85) u104 104),(R u65 Z20 65)⟩,⟨Z978,Z5119,Z978,Z978⟩,⟨Z1955,Z5672,Z1955,Z1955⟩,⟨(R u113 Z2940 113),(R Z6723 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z262,(R Z4235 u84 84),Z7663,Z262⟩,⟨(R u82 Z1328 82),(R Z5226 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2240,(R Z5788 u124 124),Z2240,Z2240⟩,⟨Z3209,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R Z510 u106 106),Z4676,(R (R Z7748 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5312 u84 84) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R (R Z6999 u70 70) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z694,Z4849,(R Z7849 u118 118),Z694⟩,⟨Z1827,(R Z5544 u106 106),Z1827,Z1827⟩,⟨Z2666,(R Z6448 u58 58),Z2666,Z2666⟩,⟨Z3620,Z7163,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R Z7577 u58 58),(R u65 Z63 65)⟩,⟨(R Z1150 u24 24),Z5142,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),Z5708,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3016 u106 106),(R Z6777 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4381,(R Z7683 u118 118),(R u79 Z344 79)⟩,⟨Z1389,(R Z5246 u84 84),Z1389,Z1389⟩,⟨Z2300,(R Z5820 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4761 u106 106),(R Z7766 u118 118),(R u76 Z594 76)⟩,⟨(R u88 Z1650 88),(R Z5452 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R (R Z7025 u70 70) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z742 79),Z4868,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,(R Z5575 u124 124),Z1854,Z1854⟩,⟨(R u49 Z2713 49),(R Z6514 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3672,(R (R Z7336 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R (R Z7614 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1242,Z5162,Z1242,Z1242⟩,⟨(R Z2130 u106 106),(R Z5730 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3081,(R Z6818 u94 94),Z3081,Z3081⟩⟩,⟨⟨(R u1 Z420 1),Z4516,(R Z7700 u94 94),(R u1 Z420 1)⟩,⟨(R Z1420 u12 12),(R Z5267 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2347,Z5890,Z2347,Z2347⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6934 u70 70) u85 85),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4782 u84 84) u124 124),Z7803,(R u76 Z613 76)⟩,⟨Z1735,(R Z5491 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2570 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,(R Z7074 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R Z5059 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,Z5605,Z1886,Z1886⟩,⟨Z2806,Z6588,Z2806,Z2806⟩,⟨Z3739,Z7358,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4197 u84 84),(R Z7640 u94 94),(R u76 Z172 76)⟩,⟨(R Z1286 u81 81),(R Z5208 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2159 u58 58),Z5755,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3151 127),Z6839,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z466,Z4604,(R Z7727 u94 94),Z466⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5285 u84 84) u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u48 Z2364 48),Z6018,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R (R Z6980 u70 70) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R Z4824 u124 124),(R (R Z7827 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1797,Z5522,Z1797,Z1797⟩,⟨(R u113 Z2633 113),(R Z6330 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5099,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1920,(R Z5641 u124 124),Z1920,Z1920⟩,⟨Z2860,(R (R (R Z6650 u40 40) u58 58) u104 104),Z2860,Z2860⟩,⟨Z3795,(R Z7394 u58 58),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5126,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5678 u124 124),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4249 u84 84),(R (R Z7669 u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R Z1337 u94 94),(R Z5230 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2244,(R Z5796 u106 106),Z2244,Z2244⟩,⟨(R (R Z3227 u94 94) u118 118),Z6875,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z4700,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R Z6096 u70 70) u118 118),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3394,(R (R (R Z7009 u40 40) u70 70) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4853,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1834,(R Z5552 u106 106),Z1834,Z1834⟩,⟨Z2679,Z6456,Z2679,Z2679⟩,⟨Z3639,(R Z7170 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,Z7591,(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),Z5147,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2084,Z5714,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6783 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,Z4400,(R (R Z7687 u58 58) u118 118),Z354⟩,⟨Z1394,(R (R Z5251 u84 84) u106 106),Z1394,Z1394⟩,⟨(R Z2319 u47 47),(R Z5840 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),(R Z6896 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4767,(R (R Z7779 u40 40) u104 104),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6150,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R (R Z7029 u70 70) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z746 79),Z4873,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1864,(R Z5584 u124 124),Z1864,Z1864⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6532 u58 58) u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3686,(R Z7342 u58 58),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u84 84),Z7619,(R u65 Z130 65)⟩,⟨Z1257,Z5171,Z1257,Z1257⟩,⟨Z2135,(R Z5735 u106 106),Z2135,Z2135⟩,⟨(R Z3094 u58 58),Z6824,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4536,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u65 Z434 65)⟩,⟨(R u76 Z1432 76),(R Z5271 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u48 Z2351 48),Z5968,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3271 63),(R Z6961 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4804,(R Z7811 u58 58),(R u76 Z617 76)⟩,⟨Z1751,(R Z5501 u124 124),Z1751,Z1751⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6288 u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5063 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1899,(R Z5610 u106 106),Z1899,Z1899⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3760,(R Z7368 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4209 u84 84),Z7644,(R u76 Z182 76)⟩,⟨Z1291,(R Z5212 u84 84),Z1291,Z1291⟩,⟨(R Z2210 u47 47),Z5760,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3162 127),Z6843,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4624 u106 106),(R (R Z7731 u58 58) u94 94),(R Z481 u12 12)⟩,⟨Z1506,(R (R Z5292 u84 84) u106 106),Z1506,Z1506⟩,⟨Z2368,(R Z6040 u70 70),Z2368,Z2368⟩,⟨Z3327,(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),Z4828,(R (R (R Z7831 u40 40) u58 58) u104 104),(R u79 Z659 79)⟩,⟨Z1808,(R Z5530 u124 124),Z1808,Z1808⟩,⟨Z2645,Z6402,Z2645,Z2645⟩,⟨Z3589,(R (R Z7130 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z934,Z5104,Z934,Z934⟩,⟨Z1929,Z5653,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6682 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3811,(R Z7413 u85 85),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R Z7431 u85 85),(R u1 Z5 1)⟩,⟨Z961,Z5112,Z961,Z961⟩,⟨Z1934,(R Z5661 u124 124),Z1934,Z1934⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6706 u58 58),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4216 u84 84),Z7649,(R u1 Z211 1)⟩,⟨(R (R Z1314 u18 18) u58 58),(R Z5219 u84 84),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2218,(R (R Z5772 u106 106) u124 124),Z2218,Z2218⟩,⟨Z3175,(R (R Z6849 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z486 76),(R Z4652 u106 106),Z7738,(R u76 Z486 76)⟩,⟨Z1516,(R Z5300 u84 84),Z1516,Z1516⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6054 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3352,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z687,Z4838,(R Z7841 u58 58),Z687⟩,⟨Z1815,(R Z5535 u106 106),Z1815,Z1815⟩,⟨Z2656,Z6416,Z2656,Z2656⟩,⟨Z3613,(R Z7150 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R (R Z7482 u58 58) u85 85),Z35⟩,⟨Z1038,Z5135,Z1038,Z1038⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z5691 u106 106) u124 124),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2961,Z6744,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4336,Z7674,(R u79 Z328 79)⟩,⟨Z1364,(R Z5236 u84 84),Z1364,Z1364⟩,⟨(R u48 Z2253 48),Z5804,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3234 63),(R Z6880 u58 58),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4753,Z7759,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1619,Z5433,Z1619,Z1619⟩,⟨(R u49 Z2510 49),Z6118,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3415,(R (R (R Z7016 u40 40) u70 70) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4859,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1843 u40 40),(R Z5564 u124 124),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6492 u58 58),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3654,(R (R (R Z7300 u40 40) u85 85) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,Z7601,(R u1 Z91 1)⟩,⟨(R u88 Z1217 88),Z5154,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2099,Z5722,Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R (R Z6792 u58 58) u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4440,(R Z7692 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,(R Z5259 u84 84),Z1401,Z1401⟩,⟨Z2330,(R (R Z5850 u106 106) u124 124),Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4773 u84 84),(R Z7790 u58 58),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6234 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R (R Z7034 u70 70) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1869 u104 104),Z5590,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2767,(R Z6562 u118 118),Z2767,Z2767⟩,⟨Z3708,(R Z7349 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z153,Z4152,(R Z7626 u58 58),Z153⟩,⟨Z1265,(R Z5177 u106 106),Z1265,Z1265⟩,⟨Z2143,Z5744,Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z6829 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4552,(R (R (R (R Z7717 u40 40) u58 58) u94 94) u104 104),(R u65 Z447 65)⟩,⟨Z1470,(R Z5277 u84 84),Z1470,Z1470⟩,⟨Z2357,(R Z5986 u94 94),Z2357,Z2357⟩,⟨(R u127 Z3294 127),(R Z6972 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4812,(R (R Z7820 u40 40) u104 104),(R u15 Z630 15)⟩,⟨(R Z1763 u106 106),Z5511,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2609 49),(R Z6302 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3553,Z7108,Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5071 u84 84) u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1907,Z5622,Z1907,Z1907⟩,⟨(R u127 Z2846 127),(R (R Z6636 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R (R (R Z7443 u58 58) u85 85) u94 94),(R u1 Z12 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5116,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1944,Z5669,Z1944,Z1944⟩,⟨(R u49 Z2929 49),(R Z6719 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4225 u84 84) u106 106),Z7657,(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1322 82),(R Z5223 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2236,Z5780,Z2236,Z2236⟩,⟨Z3197,(R (R Z6864 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z497 76),(R Z4664 u106 106),Z7744,(R u76 Z497 76)⟩,⟨(R Z1526 u22 22),(R (R Z5305 u84 84) u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2399 u106 106),(R Z6064 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3359,(R Z6996 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z691,Z4844,(R Z7846 u118 118),Z691⟩,⟨Z1821,(R Z5540 u124 124),Z1821,Z1821⟩,⟨Z2662,Z6438,Z2662,Z2662⟩,⟨Z3617,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7567 u94 94),(R u1 Z40 1)⟩,⟨Z1129,Z5139,Z1129,Z1129⟩,⟨Z2016,(R Z5705 u124 124),Z2016,Z2016⟩,⟨(R Z3013 u124 124),(R Z6768 u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4352,(R Z7680 u118 118),(R u79 Z340 79)⟩,⟨Z1371,(R (R Z5240 u84 84) u106 106),Z1371,Z1371⟩,⟨(R u76 Z2277 76),(R Z5814 u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6886 u70 70) u85 85),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4757,Z7763,(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),Z5442,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6128 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),Z4865,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1848,(R Z5569 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2705 49),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3665,Z7329,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,Z7609,(R u65 Z116 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5158 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,Z5726,Z2121,Z2121⟩,⟨(R Z3068 u124 124),Z6814,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4468,(R (R Z7696 u58 58) u94 94),(R u1 Z408 1)⟩,⟨Z1409,(R Z5263 u84 84),Z1409,Z1409⟩,⟨Z2343,(R Z5866 u124 124),Z2343,Z2343⟩,⟨Z3264,(R Z6928 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z610 76),(R Z4778 u84 84),(R (R Z7800 u40 40) u104 104),(R u76 Z610 76)⟩,⟨Z1723,(R Z5486 u124 124),Z1723,Z1723⟩,⟨(R u49 Z2544 49),(R Z6250 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3514,Z7064,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z755 79),(R Z4901 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1879,Z5599,Z1879,Z1879⟩,⟨(R Z2777 u22 22),(R (R Z6576 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3733,Z7354,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,Z4172,(R Z7633 u94 94),Z164⟩,⟨(R Z1282 u81 81),(R Z5190 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2151,(R Z5752 u124 124),Z2151,Z2151⟩,⟨(R u63 Z3138 63),(R Z6836 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z455,Z4592,(R Z7723 u94 94),Z455⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5282 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u48 Z2361 48),Z6000,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,(R Z6977 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R Z4819 u106 106),(R (R Z7824 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1788,(R Z5519 u124 124),Z1788,Z1788⟩,⟨(R u113 Z2623 113),(R Z6312 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3561,Z7114,Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5092,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,(R (R Z5636 u106 106) u124 124),Z1917,Z1917⟩,⟨(R u127 Z2852 127),(R (R Z6644 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7390 u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7462 u85 85),(R u65 Z21 65)⟩,⟨Z979,(R Z5120 u106 106),Z979,Z979⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5673 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4236 u84 84),(R Z7665 u118 118),(R Z270 u22 22)⟩,⟨(R u82 Z1329 82),(R Z5227 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2241,(R Z5789 u106 106),Z2241,Z2241⟩,⟨Z3215,(R (R (R Z6868 u40 40) u58 58) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z512,Z4684,(R (R Z7749 u40 40) u104 104),Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5420,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6080 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,(R (R Z7000 u58 58) u70 70),Z3380,Z3380⟩⟩,⟨⟨Z695,Z4850,(R Z7850 u58 58),Z695⟩,⟨Z1828,Z5548,Z1828,Z1828⟩,⟨Z2667,(R Z6450 u94 94),Z2667,Z2667⟩,⟨Z3632,(R Z7166 u58 58),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3885,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1153 u24 24),Z5143,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),Z5709,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6778 u58 58),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4383,(R Z7684 u58 58),(R u79 Z346 79)⟩,⟨Z1390,(R Z5247 u84 84),Z1390,Z1390⟩,⟨(R Z2316 u47 47),(R (R Z5821 u106 106) u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3251 127),(R Z6891 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4762,(R Z7767 u58 58),(R u76 Z595 76)⟩,⟨(R u88 Z1652 88),Z5454,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2526 113),Z6140,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R (R Z7026 u58 58) u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),(R Z4869 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1858,Z5578,Z1858,Z1858⟩,⟨(R u49 Z2719 49),(R Z6522 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,Z7338,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R (R Z7615 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1248,(R Z5163 u124 124),Z1248,Z1248⟩,⟨(R Z2131 u106 106),Z5731,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,Z6819,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z421 1),Z4520,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u1 Z421 1)⟩,⟨Z1421,(R Z5268 u84 84),Z1421,Z1421⟩,⟨Z2348,Z5918,Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4783 u84 84),(R Z7806 u118 118),(R u76 Z614 76)⟩,⟨Z1736,(R (R Z5492 u106 106) u124 124),Z1736,Z1736⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6272,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3522,(R (R (R Z7075 u40 40) u85 85) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z761 15),(R Z5060 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,(R Z5606 u124 124),Z1894,Z1894⟩,⟨(R u63 Z2808 63),(R Z6596 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3756,(R Z7360 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z174,(R Z4199 u84 84),(R (R Z7641 u94 94) u118 118),Z174⟩,⟨(R Z1287 u81 81),(R Z5209 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2162 u58 58),Z5756,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3152 127),Z6840,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z477,Z4612,(R (R Z7728 u94 94) u118 118),Z477⟩,⟨Z1501,(R Z5289 u84 84),Z1501,Z1501⟩,⟨Z2365,(R Z6022 u118 118),Z2365,Z2365⟩,⟨Z3324,(R (R Z6981 u58 58) u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z4825,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z656 79)⟩,⟨Z1798,Z5523,Z1798,Z1798⟩,⟨(R u113 Z2634 113),(R Z6338 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7123 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5100 u124 124),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1922,(R Z5650 u124 124),Z1922,Z1922⟩,⟨Z2870,(R (R (R Z6652 u40 40) u58 58) u104 104),Z2870,Z2870⟩,⟨Z3799,(R Z7395 u118 118),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u65 Z27 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5127,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5679,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2953 113),(R (R Z6730 u58 58) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4251 u84 84),(R (R Z7670 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1341,(R Z5232 u84 84),Z1341,Z1341⟩,⟨Z2245,(R Z5797 u106 106),Z2245,Z2245⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6876 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4703 u124 124),(R (R (R Z7753 u40 40) u58 58) u104 104),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5428,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6100 u58 58) u70 70),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3395,(R Z7011 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R Z719 u70 70),Z4854,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1838,Z5554,Z1838,Z1838⟩,⟨Z2685,(R (R Z6468 u40 40) u104 104),Z2685,Z2685⟩,⟨Z3641,(R Z7171 u58 58),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3954,Z7594,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1181 u85 85),Z5148,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2087,(R Z5715 u124 124),Z2087,Z2087⟩,⟨(R u63 Z3025 63),(R Z6785 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4404,(R Z7688 u94 94),(R Z375 u40 40)⟩,⟨Z1395,(R Z5255 u84 84),Z1395,Z1395⟩,⟨Z2326,(R (R Z5841 u106 106) u124 124),Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R Z6898 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4769 u84 84),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R Z7030 u58 58) u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),(R Z4874 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1865 u104 104),Z5585,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2755,Z6536,Z2755,Z2755⟩,⟨Z3688,(R Z7343 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z139,Z4132,(R Z7621 u118 118),Z139⟩,⟨Z1259,(R Z5172 u106 106),Z1259,Z1259⟩,⟨Z2137,(R (R Z5736 u106 106) u124 124),Z2137,Z2137⟩,⟨(R Z3095 u58 58),Z6825,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4544,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5272 u84 84),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u48 Z2352 48),(R Z5970 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z618,(R Z4806 u106 106),(R Z7813 u118 118),Z618⟩,⟨(R Z1759 u106 106),(R Z5506 u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2594,(R Z6290 u58 58),Z2594,Z2594⟩,⟨Z3539,Z7099,Z3539,Z3539⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5064 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1900,Z5614,Z1900,Z1900⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3761,Z7372,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4211 u84 84),(R (R Z7645 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1294,(R Z5213 u84 84),Z1294,Z1294⟩,⟨(R Z2211 u47 47),(R Z5766 u124 124),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3163 127),Z6844,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4628,(R (R (R Z7732 u58 58) u94 94) u118 118),(R Z482 u12 12)⟩,⟨Z1507,(R (R Z5293 u84 84) u106 106),Z1507,Z1507⟩,⟨Z2382,(R (R Z6042 u70 70) u85 85),Z2382,Z2382⟩,⟨Z3328,(R (R Z6986 u70 70) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),Z4829,(R (R (R (R Z7832 u40 40) u58 58) u104 104) u118 118),(R u79 Z660 79)⟩,⟨Z1809,Z5531,Z1809,Z1809⟩,⟨Z2647,Z6404,Z2647,Z2647⟩,⟨Z3596,(R Z7136 u58 58),Z3596,Z3596⟩⟩,⟨⟨Z935,Z5105,Z935,Z935⟩,⟨Z1930,Z5654,Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6686 u58 58),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3813,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R (R Z7433 u58 58) u85 85),(R u1 Z6 1)⟩,⟨Z962,(R Z5113 u124 124),Z962,Z962⟩,⟨Z1941,Z5662,Z1941,Z1941⟩,⟨Z2912,(R (R Z6712 u58 58) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4219 u84 84),(R Z7650 u118 118),(R u1 Z213 1)⟩,⟨(R u82 Z1316 82),(R (R Z5220 u84 84) u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2223,(R Z5773 u106 106),Z2223,Z2223⟩,⟨Z3177,Z6851,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z488 76),(R Z4656 u106 106),(R (R Z7741 u40 40) u104 104),(R u76 Z488 76)⟩,⟨Z1519,(R (R Z5301 u84 84) u124 124),Z1519,Z1519⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6056 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3353,(R (R (R Z6991 u58 58) u70 70) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z688,Z4839,(R (R Z7842 u58 58) u118 118),Z688⟩,⟨Z1817,Z5536,Z1817,Z1817⟩,⟨Z2658,(R (R Z6424 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3614,(R (R Z7153 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R (R Z7485 u58 58) u85 85),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R Z5136 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5692 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2998,(R Z6746 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z4340,(R Z7677 u58 58),(R u79 Z331 79)⟩,⟨Z1366,(R Z5237 u84 84),Z1366,Z1366⟩,⟨(R u48 Z2254 48),(R Z5805 u124 124),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3237 63),(R Z6881 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4754,Z7760,(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5436 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R (R (R Z7017 u40 40) u70 70) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),Z4860,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1844 u40 40),Z5565,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6494 u94 94),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3656,(R Z7304 u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,Z7602,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5155 u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2102,(R Z5723 u124 124),Z2102,Z2102⟩,⟨(R u127 Z3061 127),Z6808,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4444 u106 106),(R Z7693 u94 94),(R u88 Z385 88)⟩,⟨Z1403,(R Z5260 u84 84),Z1403,Z1403⟩,⟨Z2338,(R Z5851 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z6922 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4774 u84 84),(R Z7795 u58 58),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6242,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3508,(R (R Z7035 u58 58) u70 70),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z752 79),(R Z4892 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1870 u104 104),Z5595,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2774,(R Z6564 u118 118),Z2774,Z2774⟩,⟨Z3710,(R Z7350 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z154,Z4156,Z7627,Z154⟩,⟨Z1267,(R Z5181 u124 124),Z1267,Z1267⟩,⟨Z2145,(R Z5745 u124 124),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4556,(R Z7718 u94 94),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5278 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2358,(R Z5988 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R Z6974 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4815,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z631 15)⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R (R Z7111 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5072 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,(R Z5623 u124 124),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R (R Z6638 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3767,(R (R (R Z7382 u40 40) u58 58) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R (R (R Z7446 u40 40) u85 85) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5117,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1946 u40 40),(R Z5670 u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z6720 u70 70) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z249,(R (R Z4227 u84 84) u106 106),(R (R Z7660 u40 40) u104 104),Z249⟩,⟨(R u82 Z1323 82),(R Z5224 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2237,(R Z5786 u124 124),Z2237,Z2237⟩,⟨(R Z3198 u58 58),(R (R Z6865 u40 40) u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4668 u106 106) u124 124),(R Z7746 u118 118),(R u76 Z499 76)⟩,⟨Z1553,(R (R Z5310 u84 84) u124 124),Z1553,Z1553⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6068 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3372,(R Z6997 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z692,(R Z4847 u124 124),(R Z7847 u58 58),Z692⟩,⟨Z1822,Z5541,Z1822,Z1822⟩,⟨Z2664,(R Z6442 u118 118),Z2664,Z2664⟩,⟨Z3618,(R (R (R Z7157 u40 40) u58 58) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R (R Z7571 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1141,Z5140,Z1141,Z1141⟩,⟨(R Z2024 u104 104),Z5706,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6772 u40 40) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R Z7681 u58 58),(R u79 Z341 79)⟩,⟨Z1382,(R Z5244 u84 84),Z1382,Z1382⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5816 u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3248 127),(R Z6888 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4758,(R Z7764 u118 118),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),Z5443,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2522 49),Z6130,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3455,(R (R (R (R Z7021 u40 40) u58 58) u70 70) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R Z4866 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1852,(R (R Z5570 u106 106) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2706 49),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3668,(R Z7332 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R (R Z7612 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨Z2122,Z5727,Z2122,Z2122⟩,⟨Z3079,Z6815,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z414 1),Z4480,(R Z7697 u94 94),(R u1 Z414 1)⟩,⟨Z1412,(R Z5265 u84 84),Z1412,Z1412⟩,⟨Z2344,(R Z5868 u124 124),Z2344,Z2344⟩,⟨(R u63 Z3265 63),(R Z6929 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4779 u84 84),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u76 Z611 76)⟩,⟨Z1733,(R Z5488 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2547 49),Z6256,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R Z7066 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R Z4903 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1880,Z5600,Z1880,Z1880⟩,⟨(R Z2778 u22 22),Z6580,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3735,(R (R Z7355 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4180,(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z165 u12 12)⟩,⟨(R Z1283 u81 81),Z5191,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2154,Z5753,Z2154,Z2154⟩,⟨(R u63 Z3139 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z459,(R Z4596 u106 106),(R Z7724 u94 94),Z459⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5283 u84 84) u124 124),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u48 Z2362 48),(R (R Z6004 u40 40) u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,(R Z6978 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),Z4821,(R (R (R Z7825 u40 40) u104 104) u118 118),(R u79 Z646 79)⟩,⟨Z1789,Z5520,Z1789,Z1789⟩,⟨(R u113 Z2624 113),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3563,Z7115,Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5093,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R Z5637 u106 106),Z1918,Z1918⟩,⟨Z2855,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2855,Z2855⟩,⟨Z3793,(R Z7391 u58 58),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R (R Z7468 u40 40) u85 85) u104 104),(R u65 Z23 65)⟩,⟨Z980,Z5124,Z980,Z980⟩,⟨(R (R Z1972 u70 70) u104 104),Z5674,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2946 113),(R Z6727 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4245 u84 84) u124 124),(R (R Z7667 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1330,(R (R Z5228 u84 84) u106 106),Z1330,Z1330⟩,⟨Z2242,Z5790,Z2242,Z2242⟩,⟨(R Z3224 u118 118),Z6870,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4688 u124 124),(R (R Z7750 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5421,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2467 48),(R Z6082 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3392,(R (R (R Z7002 u40 40) u70 70) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z704,Z4851,(R (R Z7851 u58 58) u118 118),Z704⟩,⟨Z1832,(R Z5549 u124 124),Z1832,Z1832⟩,⟨Z2670,(R Z6452 u94 94),Z2670,Z2670⟩,⟨Z3633,Z7167,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R (R Z7587 u58 58) u94 94),(R u65 Z65 65)⟩,⟨(R Z1154 u24 24),Z5145,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,(R Z5710 u106 106),Z2029,Z2029⟩,⟨Z3018,(R Z6781 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z349,Z4388,(R Z7685 u118 118),Z349⟩,⟨Z1392,(R Z5248 u84 84),Z1392,Z1392⟩,⟨(R Z2317 u47 47),(R Z5826 u124 124),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3252 127),(R Z6893 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4765,(R (R Z7768 u58 58) u118 118),(R u76 Z599 76)⟩,⟨(R Z1655 u94 94),Z5455,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7027 u70 70),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),Z4870,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1859,(R Z5579 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2738 113),(R (R Z6526 u94 94) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,Z7340,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4121 u84 84),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z1254,Z5164,Z1254,Z1254⟩,⟨(R Z2133 u106 106),(R Z5732 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3092 u58 58),Z6820,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u1 Z423 1),Z4524,(R Z7707 u94 94),(R u1 Z423 1)⟩,⟨(R u76 Z1423 76),(R Z5269 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 Z2349 48),(R Z5956 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3269 63),(R (R (R Z6945 u58 58) u70 70) u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4799,Z7808,(R u76 Z615 76)⟩,⟨Z1737,(R Z5493 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2575 113),Z6276,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R Z7077 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5061 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1896,Z5607,Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R Z6600 u58 58),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3758,(R Z7361 u58 58),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4201 u84 84),(R (R Z7642 u58 58) u94 94),(R u76 Z176 76)⟩,⟨Z1288,(R Z5210 u84 84),Z1288,Z1288⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,(R Z4616 u124 124),(R (R Z7729 u58 58) u94 94),Z478⟩,⟨Z1503,(R (R Z5290 u84 84) u124 124),Z1503,Z1503⟩,⟨Z2366,(R Z6028 u58 58),Z2366,Z2366⟩,⟨Z3325,(R (R Z6982 u70 70) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),Z4826,(R (R (R Z7829 u40 40) u58 58) u104 104),(R u79 Z657 79)⟩,⟨Z1799,(R Z5525 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2635 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3577,(R Z7125 u94 94),Z3577,Z3577⟩⟩,⟨⟨Z917,Z5101,Z917,Z917⟩,⟨Z1923,Z5651,Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R Z6668 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3800,(R Z7396 u58 58),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R (R (R (R Z7473 u40 40) u58 58) u85 85) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z5128,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5680 u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z6735,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4252 u84 84),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u15 Z308 15)⟩,⟨Z1343,(R (R Z5233 u84 84) u124 124),Z1343,Z1343⟩,⟨(R u48 Z2247 48),(R Z5799 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6877 u58 58),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4708,Z7755,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5429 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6106,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3397,(R Z7012 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u94 94),Z4856,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1839 u40 40),Z5556,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2694 u124 124),Z6472,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3642,(R (R Z7172 u58 58) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3980,(R Z7595 u118 118),Z88⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5150 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2089,Z5716,Z2089,Z2089⟩,⟨(R u63 Z3031 63),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4412,(R Z7689 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1396,(R (R Z5256 u84 84) u124 124),Z1396,Z1396⟩,⟨Z2327,(R Z5842 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4770 u84 84),(R (R (R Z7781 u40 40) u58 58) u104 104),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5466 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6158,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z7031 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),(R Z4883 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1866 u104 104),(R Z5586 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2756,Z6540,Z2756,Z2756⟩,⟨Z3697,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4136,(R Z7622 u58 58),Z141⟩,⟨Z1260,(R Z5173 u106 106),Z1260,Z1260⟩,⟨Z2138,(R Z5737 u106 106),Z2138,Z2138⟩,⟨Z3096,Z6826,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),(R Z4545 u124 124),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u65 Z440 65)⟩,⟨Z1447,(R Z5274 u84 84),Z1447,Z1447⟩,⟨Z2353,Z5978,Z2353,Z2353⟩,⟨(R u63 Z3273 63),(R Z6965 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4808,(R Z7816 u58 58),(R u15 Z619 15)⟩,⟨(R Z1760 u106 106),(R Z5508 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2596 49),(R Z6292 u58 58),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R Z7105 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5066 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1901,(R Z5615 u124 124),Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R Z6624 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3762,(R Z7375 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4212 u84 84),Z7646,(R Z190 u84 84)⟩,⟨Z1300,(R Z5214 u84 84),Z1300,Z1300⟩,⟨(R Z2212 u47 47),(R Z5768 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3164 127),Z6845,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4632,Z7733,(R Z483 u12 12)⟩,⟨Z1510,(R (R Z5295 u84 84) u106 106),Z1510,Z1510⟩,⟨Z2383,(R (R Z6044 u70 70) u85 85),Z2383,Z2383⟩,⟨Z3335,(R (R Z6987 u70 70) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z669,Z4833,Z7833,Z669⟩,⟨Z1812,Z5532,Z1812,Z1812⟩,⟨Z2652,(R Z6408 u94 94),Z2652,Z2652⟩,⟨Z3601,(R (R Z7138 u40 40) u104 104),Z3601,Z3601⟩⟩,⟨⟨Z940,Z5106,Z940,Z940⟩,⟨Z1931,Z5655,Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6688 u58 58),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3816,(R (R Z7423 u85 85) u94 94),Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33036 ok33036)
