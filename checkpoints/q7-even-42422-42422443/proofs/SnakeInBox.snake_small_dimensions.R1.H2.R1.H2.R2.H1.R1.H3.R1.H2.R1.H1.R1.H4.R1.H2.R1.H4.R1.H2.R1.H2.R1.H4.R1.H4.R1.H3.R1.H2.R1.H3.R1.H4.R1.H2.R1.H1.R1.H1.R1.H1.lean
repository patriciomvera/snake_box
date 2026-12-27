import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 9003056046445689634876) (lf 57349)) (node (lf 1564827) (lf 9150566950839874437184) (lf 1564827) (lf 1564827)) (node (lf 1908933) (lf 1004403883919212594) (lf 1908933) (lf 1908933)) (node (lf 16175177961) (lf 7231970430594467725324) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268844169) (lf 7084234350616960499728) (lf 10268844169) (lf 10268844169)) (node (lf 1044936279761125512) (lf 860285394489851912) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1761367) (lf 1099000917242314812) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 8707691946493453205524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 8855301930079440338968) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 990868890211549196) (lf 4093943829) (lf 4093943829)) (node (lf 1827031) (lf 1099005865245966440) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 8707745998485074772004) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 117660629778496) (lf 3959660571) (lf 3959660571)) (node (lf 4362575931) (lf 1004410480049553444) (lf 4362575931) (lf 4362575931)) (node (lf 136905372803303) (lf 7231970428395444469768) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 8117450195821876772914) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 8707908146763358076998) (lf 2483101701)) (node (lf 6509830161) (lf 9150593980134220103758) (lf 6509830161) (lf 6509830161)) (node (lf 128657491845258) (lf 1044932977064665138) (lf 128657491845258) (lf 128657491845258)) (node (lf 16443662547) (lf 8707773006888699510796) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 136349106503696) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 909801897895477256) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967193) (lf 1098986074036666436) (lf 8120967193) (lf 8120967193)) (node (lf 16846250203) (lf 8117477200926966628372) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1004393986301149204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 8559919828922833928200) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 9003056033251550101540) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 2064508) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 1062954526426628132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 9003001997752602951730) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 138555109113976) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644899552838074382) (lf 909832140437930040) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355885498596) (lf 7748371182666264117268) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85771370446980) (lf 8265123208911926280208) (lf 85771370446980) (lf 85771370446980)) (node (lf 1974465) (lf 1099000913752653832) (lf 1974465) (lf 1974465)) (node (lf 8191345281055680184474) (lf 1098987168514957382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 9002758795676143108132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838659603) (lf 136349911810076) (lf 5838659603) (lf 5838659603)) (node (lf 8120639513) (lf 891794096455729172) (lf 8120639513) (lf 8120639513)) (node (lf 16443580645) (lf 6567779555349635563528) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 7305793449980110340134) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 8265105211006091182126) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 891817740720455718) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399416036) (lf 6125057699778824273932) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 8560172056890246201400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 122606687084582) (lf 1515687) (lf 1515687)) (node (lf 1974417) (lf 882810542942093372) (lf 1974417) (lf 1974417)) (node (lf 2039929) (lf 6789203541226405904404) (lf 2039929) (lf 2039929))) (node (node (lf 18143082815497) (lf 131951596797976) (lf 18143082815497) (lf 18143082815497)) (node (lf 4094107699) (lf 1004403881369075724) (lf 4094107699) (lf 4094107699)) (node (lf 123709890977949) (lf 1044950569250971730) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 7748461263454904713252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825410069) (lf 105565330604086) (lf 3825410069) (lf 3825410069)) (node (lf 67623924883483) (lf 1062972117538930708) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040927463) (lf 7231925392399170682888) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 6936804531906789441586) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 8265069188806141919290) (lf 270351) (lf 270351)) (node (lf 1468220762757849094) (lf 882810541734133802) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040911055) (lf 8560054939110678544396) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 8560172059089269456956) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 8560199085085080240196) (lf 155659)) (node (lf 1826967) (lf 9298167925027583557696) (lf 1826967) (lf 1826967)) (node (lf 127556637982856) (lf 882803388063408178) (lf 127556637982856) (lf 127556637982856)) (node (lf 17248952553) (lf 8707709956493916209164) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812045835) (lf 7084252365015470014480) (lf 1812045835) (lf 1812045835)) (node (lf 1342130966965346314) (lf 828737104602660872) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 135804116164807) (lf 909834889686761540) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 7453331363877431509012) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570453523) (lf 8265069170114444247064) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966112292) (lf 1044957718492545036) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12987084341976450695200) (lf 1099008059235991647) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 8707755005684329529380) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 138551351017536) (lf 10537361555) (lf 10537361555)) (node (lf 8389107771) (lf 909832139095752740) (lf 8389107771) (lf 8389107771)) (node (lf 136905372803301) (lf 8707709954294892953608) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 7453376416366379712562) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 8707854105766852788298) (lf 4630618117)) (node (lf 12953329821) (lf 123159664394326) (lf 12953329821) (lf 12953329821)) (node (lf 5033730061) (lf 1062954527366152242) (lf 5033730061) (lf 5033730061)) (node (lf 16846315731) (lf 8707854071681992327180) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 105562780467216) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452175) (lf 1004418174752014344) (lf 11745452175) (lf 11745452175)) (node (lf 1549304248956272664) (lf 1004413780866187334) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2072701) (lf 8560235087493820203028) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 860285395295158292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 7305712385186817523750) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 131956428636256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 1098968476817285156) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 6124985642184786214924) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 7231970454783723536440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164140550) (lf 8855446079352376918102) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16040714439) (lf 990896933730746424) (lf 16040714439) (lf 16040714439)) (node (lf 7986896983) (lf 6272640663966070390804) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301739535) (lf 8043483061248158040088) (lf 5301739535) (lf 5301739535)) (node (lf 3959873587) (lf 860277698176778252) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 990902975072010314) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 7231925407792333471780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282175639) (lf 9150566931048665137180) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 1004413777510744084) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906676933) (lf 7453223270889304653832) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 9002902911963730853926) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 8043618185729653817398) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 990896932522786854) (lf 141300197728441) (lf 141300197728441)) (node (lf 138554573168868) (lf 7231862344203410636812) (lf 138554573168868) (lf 138554573168868)) (node (lf 3375425) (lf 9002902921859335503928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 630578720997998600) (lf 15637880999) (lf 15637880999)) (node (lf 63228026216531) (lf 891816086688284732) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131065) (lf 7453286327881157722132) (lf 8121131065) (lf 8121131065))) (node (node (lf 1224996691971768328) (lf 8264925054926368129048) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4094058533) (lf 882810539720867852) (lf 4094058533) (lf 4094058533)) (node (lf 123160135155868) (lf 1098993770618060882) (lf 123160135155868) (lf 123160135155868)) (node (lf 9335178535360133824700) (lf 9002839860469435924516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094462613) (lf 119858981978166) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393267) (lf 1004393987374891044) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 8117369107938839773192) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 8560118010396182773810) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 8265123232001670463546) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 891806191083634730) (lf 14430101703) (lf 14430101703)) (node (lf 1974385) (lf 7305712370893166362636) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 8560181066288524214332) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 8560280149878373056580) (lf 1204357)) (node (lf 2214830105) (lf 136353267253326) (lf 2214830105) (lf 2214830105)) (node (lf 5302214667) (lf 891817741525762098) (lf 5302214667) (lf 5302214667)) (node (lf 7852679251) (lf 8560172032700990390284) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 1004406080123928584) (lf 129205167022219) (lf 129205167022219)) (node (lf 1108007568553951430) (lf 1004418178778546244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332411) (lf 9002857866071852417044) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1098983321835044876) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 6567671468958578475016) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 8707773020082839044132) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 123159127523406) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 945846088077295652) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712081641) (lf 8707745983091911983112) (lf 16712081641) (lf 16712081641)) (node (lf 3227941) (lf 9002902918560800620594) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 8707908153360427843666) (lf 9463472261)) (node (lf 15100813465) (lf 123159932829786) (lf 15100813465) (lf 15100813465)) (node (lf 7315628101) (lf 1099000916571226162) (lf 7315628101) (lf 7315628101)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 113259361976336) (lf 1946296333) (lf 1946296333)) (node (lf 16040452239) (lf 1044940126038065160) (lf 16040452239) (lf 16040452239)) (node (lf 51133398278171) (lf 990900776048754758) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 9003001981259928535060) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85772108734610) (lf 9150449837458353291292) (lf 85772108734610) (lf 85772108734610)) (node (lf 4362543159) (lf 828743701672427540) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 6936642379230459625480) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 6936804525309719674918) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 138555109113976) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 1004400584578973734) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187)) (node (lf 3506485) (lf 8117414170323392626744) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 9150593986731289870426) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717199) (lf 1044936275599810616) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130775) (lf 7231871355800711905300) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 100065759117336) (lf 11745222795) (lf 11745222795)) (node (lf 7718002739) (lf 747674510333100044) (lf 7718002739) (lf 7718002739)) (node (lf 8389369947) (lf 1044957722653294666) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719037) (lf 8117369123332002562084) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 102266258800686) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 990896931314827284) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369543845) (lf 6567788562548890320904) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 9003074048749571244070) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 9150449851752004452406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17248559289) (lf 1062954526560845862) (lf 17248559289) (lf 17248559289)) (node (lf 7449960527) (lf 8117306059743079727116) (lf 7449960527) (lf 7449960527)) (node (lf 3506497) (lf 8707809059874974351416) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188963496839159812) (lf 3383707) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1908901) (lf 1004384089891045384) (lf 1908901) (lf 1908901)) (node (lf 1522279351986053138) (lf 945859282216828988) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 136905775554793) (lf 8707664924895688933396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (node (lf 7852154917) (lf 891789698409218060) (lf 7852154917) (lf 7852154917)) (node (lf 138553499295900) (lf 1044957723861254236) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056863) (lf 7748479277853414228004) (lf 1056863) (lf 1056863))) (node (node (lf 6789122479188201341064) (lf 105565599039546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 1004400584444756004) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 6936804508817045258248) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 7305757427780161077298) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 119859653066816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 1044940128319766570) (lf 14430036103) (lf 14430036103)) (node (lf 1657395039200723052) (lf 9002812825677532119052) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195211) (lf 8707773033276978577468) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 80273610948740) (lf 3359067) (lf 9003074065242245660740) (lf 80273610948740)) (node (lf 2214797329) (lf 8855401038958056620110) (lf 2214797329) (lf 2214797329)) (node (lf 129206509461643) (lf 1004413779524010034) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 8707754992490189996044) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 1179664) (lf 13624254603) (lf 13624254603)) (node (lf 128655344099466) (lf 891817738707189768) (lf 128655344099466) (lf 128655344099466)) (node (lf 9076798001593970114710) (lf 1044942872669577284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707745989688981749780) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 9298140881439586730008) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 738671709124853780) (lf 101717107957911) (lf 101717107957911)) (node (lf 1594336947366314084) (lf 7305541231908302716936) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1827007) (lf 8560280132286187012132) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 1785946) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1004423674189283364) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 8707773004689676255240) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 8560235103986494619698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 9003074085033454960744) (lf 10000375941)) (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (node (lf 1495254456089526340) (lf 882806688410271800) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 139104933028069) (lf 6936714443421567451156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702640716170477700) (lf 123154966773776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581231) (lf 1062924286098661384) (lf 1581231) (lf 1581231)) (node (lf 138003542139083) (lf 1044957722384859206) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 6567788577942053109796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 882810540257738772) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 8117233999950018412552) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 7231970444888118886438) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230797) (lf 8855301942174068244526) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 1004406082137194534) (lf 1564847) (lf 1564847)) (node (lf 8389533805) (lf 8117234002149041668108) (lf 8389533805) (lf 8389533805)) (node (lf 3522871) (lf 7305793459875714990136) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 1368229) (lf 9298276029010826690656) (lf 1368229) (lf 1368229)) (node (lf 1695889) (lf 1062972119954849848) (lf 1695889) (lf 1695889)) (node (lf 16577781975) (lf 9002758786880050085908) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1245208) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 801717705861644300) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057693) (lf 1098989372571549770) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 6936804524210208047140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 123156980039726) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1044916484390510612) (lf 16711622809) (lf 16711622809)) (node (lf 7047274567) (lf 7231889363602151653384) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 7231952432688632627242) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 136351656640566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543813) (lf 1099000915765919782) (lf 15369543813) (lf 15369543813)) (node (lf 16175194319) (lf 6567788564747913576460) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 9003056044246666379320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (node (lf 1515657) (lf 860278797419986952) (lf 1515657) (lf 1515657)) (node (lf 119861130453138) (lf 1044957721713770556) (lf 119861130453138) (lf 119861130453138)) (node (lf 141303956283577) (lf 7305739396888977145876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187981) (lf 102264782405656) (lf 1187981) (lf 1187981)) (node (lf 7852236857) (lf 945860934504169484) (lf 7852236857) (lf 7852236857)) (node (lf 778327) (lf 1099000919389798492) (lf 778327) (lf 778327)) (node (lf 909407) (lf 9002857874867945439268) (lf 909407) (lf 909407))) (node (node (lf 828750302635278472) (lf 136351925076026) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 860290893927120932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1621357445551800420) (lf 8117396129536604045320) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391773) (lf 8707709977384637136946) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 138551351017536) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1098983323848310826) (lf 13356277897) (lf 13356277897)) (node (lf 16175194349) (lf 8117396131735627300876) (lf 16175194349) (lf 16175194349)) (node (lf 3539277) (lf 8560280145480326545468) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 9003074060844199149628) (lf 155653)) (node (lf 1826971) (lf 9298140903429819285568) (lf 1826971) (lf 1826971)) (node (lf 1613961) (lf 860290894866645042) (lf 1613961) (lf 1613961)) (node (lf 17248952557) (lf 7453331359479384997900) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187977) (lf 83572547584016) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 801715506838388744) (lf 1400875) (lf 1400875)) (node (lf 5839151175) (lf 891820491177246788) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 9002839851673342902292) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 9150449835259330035736) (lf 5570207763) (lf 5570207763)) (node (lf 7852236837) (lf 1004423672578670604) (lf 7852236837) (lf 7852236837)) (node (lf 1827023) (lf 1099005860212703327) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 9002893903664964468772) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 123158187999296) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 891817740586237988) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016103) (lf 7453331357280361742344) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 8560172053591711318066) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 9003056051943247773766) (lf 4630585349)) (node (lf 6510092321) (lf 9298167932724164952142) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212746) (lf 1044940128856637490) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16443662515) (lf 9002920912068589207564) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 7084369458605781860368) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 1004413776705437704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 189124053827670) (lf 1098986069003329604) (lf 189124053827670) (lf 189124053827670)) (node (lf 16846250171) (lf 8560199058696801173524) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 1277980) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418983) (lf 860280997248581652) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 8707493781512778776584) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 9003074047650059616292) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 123159664394326) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 1062939679261450276) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846266603) (lf 9003056017858387312648) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 8707908135768241799218) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 1324087980348203014) (lf 8265123247394833252438) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13893198023) (lf 1004413779926663224) (lf 13893198023) (lf 13893198023)) (node (lf 138554908754148) (lf 8560027921910960783380) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771571798148) (lf 7084252369413516525592) (lf 85771571798148) (lf 85771571798148)) (node (lf 1974417) (lf 860268902083624972) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675162) (lf 1099000917913403462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 6789167521225479897124) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 138548935098396) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 1004411578487455764) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638241477) (lf 6789140484234552836104) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 7453367402570055188518) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 9150548926545760272430) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 1004411579695415334) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957302051044) (lf 6567779557548658819084) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506491) (lf 8707746009480191049784) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368201) (lf 122608834625599) (lf 1368201) (lf 1368201)) (node (lf 16175079569) (lf 882808887433527356) (lf 16175079569) (lf 16175079569)) (node (lf 8121147497) (lf 6936777493816350752788) (lf 8121147497) (lf 8121147497))) (node (node (lf 1224988445433233416) (lf 136349643374616) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825623077) (lf 860290892316508172) (lf 3825623077) (lf 3825623077)) (node (lf 139103053766813) (lf 1044957723190165586) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131196) (lf 8117396144929766834212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214797321) (lf 113261912113206) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550665754) (lf 1098983322371915796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 7305712368694143107080) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 7231952437086679138354) (lf 3375377) (lf 3375377))) (node (node (lf 778273) (lf 119859250413626) (lf 778273) (lf 778273)) (node (lf 1468229558850871302) (lf 882798991828877354) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911023) (lf 6789203536828359393292) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 8707746011679214305340) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1161938600137375748) (lf 3277139) (lf 8707773037675025088580) (lf 1161938600137375748)) (node (lf 1564815) (lf 117661569302606) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 882810542271004722) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 9002857861673805905932) (lf 1974505) (lf 1974505))) (node (node (lf 2885787659) (lf 85771570872336) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 1004403881100640264) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 909834883244310596) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 8117414150532183326740) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 117657945423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363716799950966112276) (lf 1062954524816015372) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 17248821469) (lf 1099008066416705644) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 9002902910864219226148) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 1687630) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 909817291058266148) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016101) (lf 9002857859474782650376) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 8117459203021131530290) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 8707908148962381332554) (lf 2483200005)) (node (lf 15100813469) (lf 131955757547606) (lf 15100813469) (lf 15100813469)) (node (lf 7315628107) (lf 1062947375842844722) (lf 7315628107) (lf 7315628107)) (node (lf 16846315699) (lf 9003001976861882023948) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957195) (lf 8265006115321614434320) (lf 1140957195) (lf 1140957195)) (node (lf 16040452267) (lf 990896930509520904) (lf 16040452267) (lf 16040452267)) (node (lf 189124053827608) (lf 945864786217418822) (lf 189124053827608) (lf 189124053827608)) (node (lf 70926889361469) (lf 9002956945263654748180) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 801722103908155412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 6272559592575707807752) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8560090982201348735014) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 136354475212896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1099000915631702052) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 6567707499954620760076) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 7305757431078695960632) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 9298167937122211463254) (lf 12282355879) (lf 12282355879)) (node (lf 13893165199) (lf 990893079467360312) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 6567788569145960087572) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 8264843990133075312664) (lf 5301723147) (lf 5301723147)) (node (lf 3691405331) (lf 738667311078342668) (lf 3691405331) (lf 3691405331)) (node (lf 6510321755) (lf 1004423676739420234) (lf 6510321755) (lf 6510321755)) (node (lf 139105067049149) (lf 7305712384087305895972) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429659287) (lf 9150593952646429409308) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184567) (lf 945860935041040404) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 8560199068592405823526) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 105565330604086) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559201) (lf 1004423674323501094) (lf 12953559201) (lf 12953559201)) (node (lf 1957999) (lf 7305649320498383061004) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 8117477220718175928376) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188959098322862084) (lf 3416479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733513) (lf 1004379691844468744) (lf 15637733513) (lf 15637733513)) (node (lf 50033618214931) (lf 1004411581171810364) (lf 50033618214931) (lf 50033618214931)) (node (lf 8658034793) (lf 7748434233061047418900) (lf 8658034793) (lf 8658034793))) (node (node (lf 9731956877) (lf 9150368770466037219352) (lf 9731956877) (lf 9731956877)) (node (lf 4094058517) (lf 882782499154460684) (lf 4094058517) (lf 4094058517)) (node (lf 1135030266232520860) (lf 1099000918718709842) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 7231970443788607258660) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88520954912905) (lf 123157516910646) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 860280998322323492) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 8560090965708674318344) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 8707691962986127622194) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 113262583201856) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 909820589593149482) (lf 15503843527) (lf 15503843527)) (node (lf 62129856946281) (lf 7748434228663000907788) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 8707755018878469062716) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 8707854102468317904964) (lf 1138823)) (node (lf 2214830097) (lf 138552290541646) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 1004411580500721714) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 8707745985290935238668) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 102266259726474) (lf 882810539452432392) (lf 102266259726474) (lf 102266259726474)) (node (lf 999917328870719638) (lf 990899676537126980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7453367392674450538516) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1098955282677751820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 6789032397843495747592) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 9002920925262728740900) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 136353267253326) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 1004418176631062564) (lf 8389107741) (lf 8389107741)) (node (lf 16712081641) (lf 9002893888271801679880) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 8560199075189475590194) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 9003074072938827055186) (lf 10000343173)) (node (lf 12953329809) (lf 131956025983066) (lf 12953329809) (lf 12953329809)) (node (lf 6241689613) (lf 860290895269298232) (lf 6241689613) (lf 6241689613)) (node (lf 8389599349) (lf 6125057704176870785044) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887580933094851559428) (lf 7896134284241535614992) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1044909887320743944) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 1004423676470984774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 8707908119275567382548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83572884127876) (lf 113260167282716) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825655833) (lf 1004403881905946644) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 7231790284410349322248) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 7231952430489609371686) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186389) (lf 7600878309163263246382) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581247) (lf 860288695038050342) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 7305577262904345001996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8560136028093227171896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 9298167939321234718810) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 1044957721445335096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 7305658332095684329492) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 102264782405656) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 1004393985764278284) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869853) (lf 1062960575552520266) (lf 6241869853) (lf 6241869853)) (node (lf 141304224653533) (lf 8560090981101837107236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 105564793733166) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 990873288258060308) (lf 12953526425) (lf 12953526425)) (node (lf 9003074085041038983332) (lf 6936723444023752441864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 6936777505910978658346) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 117659958689846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 1062972118746890278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 8560027917512914272268) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 9002956965054864048184) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10268778631) (lf 3408255) (lf 10268778631) (lf 10268778631)) (node (lf 12416491657) (lf 860277697908342792) (lf 12416491657) (lf 12416491657)) (node (lf 1522279352254488594) (lf 1004418178241675324) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 136905775554745) (lf 9002812830075578630164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940489) (lf 8264961083723387158552) (lf 9731940489) (lf 9731940489)) (node (lf 7852154901) (lf 1004411577950584844) (lf 7852154901) (lf 7852154901)) (node (lf 1826911) (lf 1062970471157170268) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 8117414159328276348964) (lf 1007735) (lf 1007735))) (node (node (lf 720660063086346376) (lf 113262180548666) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109979) (lf 860288694903832612) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 7453331380370105925682) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 123158187999296) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1044928579018416170) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657395039200723048) (lf 6936804511016068513804) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244363) (lf 9002920938456868274236) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 8560199086184591867974) (lf 1089541)) (node (lf 4362346521) (lf 8265123242996786741326) (lf 4362346521) (lf 4362346521)) (node (lf 128657491869899) (lf 945860937054306354) (lf 128657491869899) (lf 128657491869899)) (node (lf 111830139851395719213236274) (lf 9002902897670079692812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422538) (lf 891787499385962504) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8120967255) (lf 1044957722250641476) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 9002893894868871446548) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 8855446045267516456984) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 1004392886789505044) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 7453115184498247565320) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 8707854084876131860516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 1835104) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 1044940127917113380) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742795) (lf 9002920909869565952008) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 9002956961756329164850) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 160535408844804) (lf 136354475212896) (lf 160535408844804) (lf 160535408844804)) (node (lf 1695823) (lf 1004410481391730744) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 7231862348601457147924) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 136349106503696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433745) (lf 1062972116733624328) (lf 1433745) (lf 1433745)) (node (lf 121510733373595) (lf 1062958370959122502) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 6789149506826970382372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 119857237147676) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 882786897200971796) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 8560136018197622521894) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730843) (lf 7896134300734210031662) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 882810541465698342) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 8559955859918876213260) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277113) (lf 7453367412465659838520) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 12416508069) (lf 122605479125012) (lf 12416508069) (lf 12416508069)) (node (lf 15101190289) (lf 1098983324787834936) (lf 15101190289) (lf 15101190289)) (node (lf 16577781943) (lf 6567806583544469602324) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 117657945423896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 1004400582834143244) (lf 133053122240658) (lf 133053122240658)) (node (lf 8389369885) (lf 1098989367538212938) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 7231952429390097743908) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1677910037) (lf 136351119769646) (lf 1677910037) (lf 1677910037)) (node (lf 1116998273120780440) (lf 1044957719029415956) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047274535) (lf 9002776794681489833992) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 7231970447087142141994) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615890572) (lf 138550679928886) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15302434948) (lf 860285396771553322) (lf 15302434948) (lf 15302434948)) (node (lf 16175194287) (lf 6789149493632830849036) (lf 16175194287) (lf 16175194287)) (node (lf 3227973) (lf 9003074058645175894072) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10268778629) (lf 5756068777307456864272) (lf 10268778629) (lf 10268778629)) (node (lf 1908921) (lf 747672311309844488) (lf 1908921) (lf 1908921)) (node (lf 133055269986450) (lf 1062954528037240892) (lf 133055269986450) (lf 133055269986450)) (node (lf 136905641238713) (lf 7453313349478921994260) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187977) (lf 105563317338136) (lf 1187977) (lf 1187977)) (node (lf 3825508373) (lf 945832893937762316) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 1062977068226936936) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 7453367401470543560740) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302635262088) (lf 138550948364346) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150619963546) (lf 1004406082002976804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1621361843598311524) (lf 8560117987306438590472) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473693) (lf 9002857882564526833714) (lf 3473693) (lf 3473693))) (node (node (lf 1826977) (lf 8265105220901695832128) (lf 1826977) (lf 1826977)) (node (lf 1908935) (lf 1098971775352168490) (lf 1908935) (lf 1908935)) (node (lf 16175194345) (lf 8560117989505461846028) (lf 16175194345) (lf 16175194345)) (node (lf 3359055) (lf 8707854098070271393852) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3162451) (lf 7453376426261984362564) (lf 90119)) (node (lf 1237135) (lf 8855446067257749012544) (lf 1237135) (lf 1237135)) (node (lf 15637979273) (lf 846774592856358962) (lf 15637979273) (lf 15637979273)) (node (lf 17248952557) (lf 8117414146134136815628) (lf 17248952557) (lf 17248952557))) (node (node (lf 1253513) (lf 8264825971336519286800) (lf 1253513) (lf 1253513)) (node (lf 1342130966965370923) (lf 1004400582565707784) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7986667603) (lf 891820484734795844) (lf 7986667603) (lf 7986667603)) (node (lf 1121531563521933496) (lf 7231970434992514236436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570224147) (lf 9298023787849274884120) (lf 5570224147) (lf 5570224147)) (node (lf 7852236821) (lf 1044940126306500620) (lf 7852236821) (lf 7852236821)) (node (lf 1843297) (lf 1099005867393450088) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 7453376408669798318116) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 131954281152576) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 891802892548751396) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016103) (lf 8117414143935113560072) (lf 16712016103) (lf 16712016103)) (node (lf 3440927) (lf 8707746006181656166450) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 9003074066341757288518) (lf 1409392645)) (node (lf 10805813401) (lf 9298276019115222040654) (lf 10805813401) (lf 10805813401)) (node (lf 6241738821) (lf 1044932977064927282) (lf 6241738821) (lf 6241738821)) (node (lf 16577880275) (lf 9002956940865608237068) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 945860934235734024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 189122443132952) (lf 1099000917779185732) (lf 189122443132952) (lf 189122443132952)) (node (lf 16846119099) (lf 8707773011286746021908) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946361877) (lf 123155772080156) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 1004396185324437524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 9002641686692668473352) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 6936777503711955402790) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 138552827412566) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 1062972118612672548) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906726091) (lf 9003074032256896827400) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 9003056040948131495986) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114369164197927) (lf 8855419057754612645974) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 16040714443) (lf 1004418177973239864) (lf 16040714443) (lf 16040714443)) (node (lf 138555110105316) (lf 8707601874500905631764) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 131954281660560) (lf 666609717040283660) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956933029609626) (lf 945866978798223434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 6789203550022498926628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893331) (lf 8043744272225569259548) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242404376) (lf 909832138022010900) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15638241445) (lf 6936714436824497684488) (lf 15638241445) (lf 15638241445)) (node (lf 9482761497348356702400) (lf 8707745999584586399782) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506840682637) (lf 9150593962542034059310) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 1004413778718703654) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554573168874) (lf 6789140486433576091660) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522875) (lf 9002893914660080746552) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1908903) (lf 127558314950719) (lf 1908903) (lf 1908903)) (node (lf 131956429406352) (lf 1004410481660166204) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121131113) (lf 7231925398996240449556) (lf 8121131113) (lf 8121131113))) (node (node (lf 1224996691971784716) (lf 138548666662936) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825623061) (lf 846753702135431180) (lf 3825623061) (lf 3825623061)) (node (lf 139103322218653) (lf 1062964968028889170) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8560118002699601379364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410057) (lf 1490998) (lf 3825410057) (lf 3825410057)) (node (lf 103916399648939) (lf 1099000914557960212) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257863) (lf 7453286321284087955464) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 7305739413381651562546) (lf 3408145) (lf 3408145))) (node (node (lf 221207) (lf 123157785346106) (lf 221207) (lf 221207)) (node (lf 1468229559387742214) (lf 1004410480452206634) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040714415) (lf 6936777489418304241676) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 9002893916859104002108) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 9002920942854914785348) (lf 1106053)) (node (lf 1826959) (lf 119860592590926) (lf 1826959) (lf 1826959)) (node (lf 6107553867) (lf 882803389875388466) (lf 6107553867) (lf 6107553867)) (node (lf 2105585) (lf 7453367388276404027404) (lf 2105585) (lf 2105585))) (node (node (lf 5033271307) (lf 8264843985735028801552) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 860290892048072712) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164759) (lf 1004413780731969604) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 8560136008302017871892) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 1062926485121916940) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15101304993) (lf 5460866824533992112136) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 8117477209723059650596) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 117661569302606) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 1004413778584485924) (lf 4362575901) (lf 4362575901)) (node (lf 16712016101) (lf 7453367386077380771848) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 8560181060790966075442) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 9003056054142271029322) (lf 4630683653)) (node (lf 10805780625) (lf 136353804124246) (lf 10805780625) (lf 10805780625)) (node (lf 6241738765) (lf 1062972119552196658) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 8707908114877520871436) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 8855301925681393827856) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745419407) (lf 990866691188293640) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 945864779774967878) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8560280123490093989908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 702645114753925252) (lf 105563585773596) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 1004400583371014164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 6567707497755597504520) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 8707664934791293583398) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 138553498501216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 1004396186532397094) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 7453331383668640809016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 9150666042126304673878) (lf 11745419399) (lf 11745419399)) (node (lf 16040714383) (lf 1004423675531460664) (lf 16040714383) (lf 16040714383)) (node (lf 16712130803) (lf 6789149498030877360148) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723143) (lf 9150287705672744402968) (lf 5301723143) (lf 5301723143)) (node (lf 7717969971) (lf 1004392886252634124) (lf 7717969971) (lf 7717969971)) (node (lf 68725987057755) (lf 1044946177043005514) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 7453286336677250744356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 9298275991627431346204) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 945837291984273428) (lf 12416639129) (lf 12416639129)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 8707908129171172032550) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730837) (lf 8265006136212335362102) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559293) (lf 1044926379995160614) (lf 17248559293) (lf 17248559293)) (node (lf 7584211023) (lf 7453223273088327909388) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 8560199078488010473528) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188963496369373188) (lf 3473789) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515685) (lf 860268901815189512) (lf 1515685) (lf 1515685)) (node (lf 1522279352254513235) (lf 909830485197799484) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8121032761) (lf 8117369114535909539860) (lf 8121032761) (lf 8121032761))) (node (node (lf 9731956877) (lf 6863008534118911098904) (lf 9731956877) (lf 9731956877)) (node (lf 7852236851) (lf 1004410478438940684) (lf 7852236851) (lf 7852236851)) (node (lf 1135030266232520860) (lf 1044956072647655516) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 7305757420083579682852) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349909) (lf 136351656640566) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393259) (lf 1004396186398179364) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 8707664918298619166728) (lf 16577781959) (lf 16577781959)) (node (lf 3391763) (lf 9002839868166017318962) (lf 3391763) (lf 3391763))) (node (node (lf 778263) (lf 7896134310629814681664) (lf 778263) (lf 778263)) (node (lf 13893165191) (lf 945860936517435434) (lf 13893165191) (lf 13893165191)) (node (lf 70926084186217) (lf 8560090967907697573900) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 8117477222917199183932) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 8707908145663846449220) (lf 1204359)) (node (lf 4362346525) (lf 8043744299713359953998) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694858) (lf 909832140035276850) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7986896979) (lf 9002893890470824935436) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 128655344124075) (lf 882780300131205128) (lf 128655344124075) (lf 128655344124075)) (node (lf 1108007568553951382) (lf 1004423676336767044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 8117450179329202356244) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 138548666662936) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1099000914021089292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 6936606350433440595976) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 8560235096289913225252) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 138552290541646) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187741) (lf 990896932388569124) (lf 106115557187741) (lf 106115557187741)) (node (lf 1974505) (lf 7453376393276635529224) (lf 1974505) (lf 1974505)) (node (lf 3309861) (lf 9002920932959310135346) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 8707908158857985982556) (lf 11074084997)) (node (lf 15101075617) (lf 136354072559706) (lf 15101075617) (lf 15101075617)) (node (lf 7315431437) (lf 1004406083345154104) (lf 7315431437) (lf 7315431437)) (node (lf 13724936103172250681444) (lf 6567779561946705330196) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720907) (lf 117657408552976) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 1044957718224109576) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 1044943978019749958) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 9003056024455457079316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771907383428) (lf 7896134290838605381660) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 860290892853379092) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 7305577260705321746440) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 8707691956389057855526) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 7600896323561772761134) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 1004403883113906214) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 8707709980683172020280) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 9298276025712291807322) (lf 15503515783) (lf 15503515783)) (node (lf 1843407) (lf 1062954527768805432) (lf 1843407) (lf 1843407)) (node (lf 16577880279) (lf 8560036929110215540756) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 105563317338136) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 765688908842614796) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389402717) (lf 1062960569982378058) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 8707664933691781955620) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 113261375242286) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 1004423673115541524) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 9002758780282980319240) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 7231925411090868355114) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 119858981978166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 1098983323579875366) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 8707601870102859120652) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 8707854095871248138296) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778631) (lf 3441023) (lf 10268778631) (lf 10268778631)) (node (lf 15637880997) (lf 738665112055087112) (lf 15637880997) (lf 15637880997)) (node (lf 12470512453668972421138) (lf 1004423675799896124) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 136905775456441) (lf 6936804515414115024916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715085) (lf 8855256894083166552088) (lf 10805715085) (lf 10805715085)) (node (lf 4094107685) (lf 909804096918732812) (lf 4094107685) (lf 4094107685)) (node (lf 794719) (lf 1062970465587028060) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 8560136017098110894116) (lf 1007727) (lf 1007727))) (node (node (lf 828750302635278484) (lf 1523770) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010609527555859234970) (lf 828752497765449764) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 8117414167024857743410) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 131954281152576) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442438) (lf 1062942977796333610) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192107241) (lf 7231952416195958210572) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342667) (lf 8560235109484052758588) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 872488965) (lf 3490139) (lf 9002920943954426413126) (lf 872488965)) (node (lf 6509830169) (lf 8855419053356566134862) (lf 6509830169) (lf 6509830169)) (node (lf 119860593516682) (lf 990896933328093234) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577896691) (lf 8117477196528920117260) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 119856431841296) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1004411577682149384) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 1062957271447494724) (lf 6510272537) (lf 6510272537)) (node (lf 16846315739) (lf 8560181044298291658772) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 9150666008041444212760) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 860278798225293332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 7748263089678137262088) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 9003001990056021557284) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 1966192) (lf 33537051025421) (lf 33537051025421)) (node (lf 105565801365660) (lf 1044925280483532836) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315742763) (lf 8560280116893024223240) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 8560280139982768406578) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3260777) (lf 13221601413) (lf 13221601413)) (node (lf 15302172804) (lf 138553498501216) (lf 15302172804) (lf 15302172804)) (node (lf 12322920488879339945998) (lf 891813887665029176) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863588) (lf 7305649324896429572116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79174300680324) (lf 138548129792016) (lf 79174300680324) (lf 79174300680324)) (node (lf 1974447) (lf 1098983321566609416) (lf 1974447) (lf 1974447)) (node (lf 138003407855819) (lf 1062972120894373958) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 6936723459416915230756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838675991) (lf 123155772080156) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 1004410478975811604) (lf 4362543129) (lf 4362543129)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 8707709970787567370278) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 8265069182209072152622) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 882796792805621798) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104396091627) (lf 8707529812508821061644) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 7748515317645549535288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 11208532105) (lf 122606552866852) (lf 11208532105) (lf 11208532105)) (node (lf 1974497) (lf 1098979471933562936) (lf 1974497) (lf 1974497)) (node (lf 16577650871) (lf 6789167512429386874900) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 119856968712216) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 860288693293219852) (lf 133053390676114) (lf 133053390676114)) (node (lf 12839492374438441861148) (lf 1099000918181838922) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 7305739405685070168100) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31337759285257) (lf 138550143057966) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1062954525352886292) (lf 1531963) (lf 1531963)) (node (lf 7449927751) (lf 6789203534629336137736) (lf 7449927751) (lf 7449927751)) (node (lf 3293449) (lf 8560136020396645777450) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 9298276005921082507318) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1004400584847409194) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 6936723446222775697420) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 7453367414664683094076) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122437) (lf 83572547584016) (lf 1122437) (lf 1122437)) (node (lf 1908873) (lf 1004393985495842824) (lf 1908873) (lf 1908873)) (node (lf 133055538421906) (lf 1062972120223285308) (lf 133055538421906) (lf 133055538421906)) (node (lf 141303956185273) (lf 8117396136133673811988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319057) (lf 8043645190834743672856) (lf 1319057) (lf 1319057)) (node (lf 7852204069) (lf 1004418175020449804) (lf 7852204069) (lf 7852204069)) (node (lf 1843423) (lf 1062977062656868447) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 8117450188125295378468) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 882810541331480612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361844068098150) (lf 8707691939896383438856) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490077) (lf 7305793456577180106802) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 9298122889031309770816) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 1099000916034355242) (lf 1630345) (lf 1630345)) (node (lf 1974511) (lf 8707691942095406694412) (lf 1974511) (lf 1974511)) (node (lf 3408207) (lf 9003002003250161090620) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155655) (lf 3195219) (lf 8117477227315245695044) (lf 155655)) (node (lf 1564823) (lf 9150593972437638709312) (lf 1564823) (lf 1564823)) (node (lf 1908873) (lf 1004406082942500914) (lf 1908873) (lf 1908873)) (node (lf 1974509) (lf 8560136003903971360780) (lf 1974509) (lf 1974509))) (node (node (lf 1138699) (lf 9150269686876188377104) (lf 1138699) (lf 1138699)) (node (lf 1342130966160039946) (lf 860288693024784392) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5839151127) (lf 1004411581708681284) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 7305757411287486660628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 113259898847256) (lf 5570256915) (lf 5570256915)) (node (lf 7852040213) (lf 1044912086343999500) (lf 7852040213) (lf 7852040213)) (node (lf 8657838173) (lf 1099008064269221996) (lf 8657838173) (lf 8657838173)) (node (lf 2056439) (lf 8560181053094384680996) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 136352327729216) (lf 6107389979) (lf 6107389979)) (node (lf 4094124061) (lf 1004411579561197604) (lf 4094124061) (lf 4094124061)) (node (lf 1908967) (lf 8560136001704948105224) (lf 1908967) (lf 1908967)) (node (lf 3473695) (lf 9002893911361545863218) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 8560280153176907939914) (lf 2483134469)) (node (lf 10805813393) (lf 119861129461846) (lf 10805813393) (lf 10805813393)) (node (lf 7315480645) (lf 1044957721042681906) (lf 7315480645) (lf 7315480645)) (node (lf 16577880243) (lf 8560280119092047478796) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 102264245534736) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 945830694914506760) (lf 11745452199) (lf 11745452199)) (node (lf 189124053745688) (lf 909835982755938374) (lf 189124053745688) (lf 189124053745688)) (node (lf 9298289549712696230074) (lf 9002920916466635718676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182728842672787832836) (lf 138548935098396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 801722101760671764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 133056612319460) (lf 6051198663690790535176) (lf 133056612319460) (lf 133056612319460)) (node (lf 8658034801) (lf 7231925408891845099558) (lf 8658034801) (lf 8658034801))) (node (node (lf 85835946946058649289785356) (lf 123159932829786) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550108) (lf 1098983323445657636) (lf 138551351550108) (lf 138551351550108)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 9003074055346641010738) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 9298140915524447191126) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13893197967) (lf 990893079265796152) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 9002749779680795328532) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 7895909108658213191704) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 1004384090159480844) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1004418179181199434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 6936777502612443775012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893319) (lf 8265105201110486532124) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 909808494965243924) (lf 12953526455) (lf 12953526455)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 9002893904764476096550) (lf 3162371) (lf 3162371))) (node (node (lf 121508719763613) (lf 102266795671606) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559225) (lf 1004418176765280294) (lf 12953559225) (lf 12953559225)) (node (lf 138554371817700) (lf 6936714439023520940044) (lf 138554371817700) (lf 138554371817700)) (node (lf 3350935) (lf 8707755016679445807160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416508041) (lf 860264503768612872) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 891817742196850748) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 7305712375291212873748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 7895990173451506008088) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852204083) (lf 1004406080392364044) (lf 7852204083) (lf 7852204083)) (node (lf 138553499295962) (lf 1062972121699680338) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513899808129212) (lf 8707691955289546227748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122774184073) (lf 117659958689846) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648923) (lf 860278799299035172) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257831) (lf 7748434226463977652232) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 8117396152626348228658) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 138550948364346) (lf 221199) (lf 221199)) (node (lf 12027736550504854511622) (lf 891817740988891178) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8855513644349823500462) (lf 7231925394598193938444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 8117459208518689669180) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 9002956971651933814852) (lf 1138821)) (node (lf 8191210140627507527822) (lf 123159127523406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7181295691) (lf 1004410480989077554) (lf 7181295691) (lf 7181295691)) (node (lf 1990771) (lf 8117450174931155845132) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 8855139796094808195088) (lf 2885902347) (lf 2885902347)) (node (lf 129204361715851) (lf 846751503112175624) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116066455) (lf 945863680263340100) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 8707709960891962720276) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1062972117002059788) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 6051162634893771505672) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 8560199067492894195748) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 119860592590926) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 945860936114782244) (lf 8389140541) (lf 8389140541)) (node (lf 1908965) (lf 8117450172732132589576) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 8707755013380910923826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 9003074068540780544074) (lf 4630814725)) (node (lf 12953329817) (lf 138552827412566) (lf 12953329817) (lf 12953329817)) (node (lf 7315480589) (lf 1098983324385181746) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 9003056020057410568204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957189) (lf 9150449830861283524624) (lf 1140957189) (lf 1140957189)) (node (lf 16040452263) (lf 1004423672310235144) (lf 16040452263) (lf 16040452263)) (node (lf 51133398278219) (lf 1004418178912763974) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 8707854076080038838292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702645114753925252) (lf 8265006121918684200988) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1515577) (lf 860288693830090772) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 9002812839971183280166) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 136355548954736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 860285396503117862) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 7748479288848530505784) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 8855446081551400173658) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717255) (lf 1044940129259290680) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 6936723450620822208532) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 95667712540696) (lf 5301985295) (lf 5301985295)) (node (lf 3959840787) (lf 860278797688422412) (lf 3959840787) (lf 3959840787)) (node (lf 53332555816989) (lf 1044946171204460618) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 7748434241857140441124) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 100067235512366) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 1004418175557320724) (lf 16711622839) (lf 16711622839)) (node (lf 16443547813) (lf 9002749773083725561864) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 9003056034351061729318) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 8855301946572114755638) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526433) (lf 1044957720237375526) (lf 12953526433) (lf 12953526433)) (node (lf 7584210991) (lf 7748371178268217606156) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 8707773031077955321912) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188963496839159814) (lf 3359103) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1351817) (lf 666607518017028104) (lf 1351817) (lf 1351817)) (node (lf 1522266157846519826) (lf 1004413780195098684) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 113643749955258445950943288) (lf 8560090972305744085012) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187983) (lf 7084369463003828371480) (lf 1187983) (lf 1187983)) (node (lf 3422855189) (lf 891817738975625228) (lf 3422855189) (lf 3422855189)) (node (lf 138553297944732) (lf 1044956066809110620) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 7453331372673524531236) (lf 1056887) (lf 1056887))) (node (node (lf 101715094446217) (lf 138550679928886) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 860285396368900132) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 9002812823478508863496) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 7231970451485188653106) (lf 3195157) (lf 3195157))) (node (node (lf 778255) (lf 117660629778496) (lf 778255) (lf 778255)) (node (lf 15503909063) (lf 1004423674591936554) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323242088) (lf 8707664920497642422284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 8560199080687033729084) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3342681) (lf 9003056050843736145988) (lf 1204363)) (node (lf 6509830173) (lf 8265105228598277226574) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 909824987639660594) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332435) (lf 8560181039900245147660) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 113259361976336) (lf 11476770955) (lf 11476770955)) (node (lf 128654538793098) (lf 1004410478170505224) (lf 128654538793098) (lf 128654538793098)) (node (lf 1108007568553853078) (lf 1044942878508122180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 8560172037099036901396) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 8855401009271242670104) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 860277698713649172) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 7231754255613330292744) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 9002956954059747770404) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1753174) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 990882084351082532) (lf 139101174472891) (lf 139101174472891)) (node (lf 2040041) (lf 8560199052099731406856) (lf 2040041) (lf 2040041)) (node (lf 3326245) (lf 8117513246216660074546) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 9003056064037875679324) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 138553095848026) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7315628045) (lf 882810542673657912) (lf 7315628045) (lf 7315628045)) (node (lf 139104933028083) (lf 6789140490831622602772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 119856431841296) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1062954524547579912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 1044943972181205062) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 9003074038853966594068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85772108734596) (lf 8265069172313467502620) (lf 85772108734596) (lf 85772108734596)) (node (lf 35737953558553) (lf 1004406080929234964) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 7748299118475156291592) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 9002839861568947552294) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186381) (lf 105564793733166) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 860290894061338662) (lf 1564855) (lf 1564855)) (node (lf 68727060930667) (lf 7748299120674179547148) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 9150666047623862812768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1974479) (lf 1062950674377728056) (lf 1974479) (lf 1974479)) (node (lf 16577880247) (lf 8707610881700160389140) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 113259898847256) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 860285394758287372) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510321693) (lf 1062972121162809418) (lf 6510321693) (lf 6510321693)) (node (lf 141304224522429) (lf 9002812838871671652388) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7896026202252887867526) (lf 1425454) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 1044940126843371540) (lf 136902151184537) (lf 136902151184537)) (node (lf 7449944167) (lf 6789167505832317108232) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 8560090984400371990570) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 123157516910646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178127595151364) (lf 1098969576328912934) (lf 178127595151364) (lf 178127595151364)) (node (lf 16175194343) (lf 9002749775282748817420) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 8707908139066776682552) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 15637717129) (lf 1004392885984198664) (lf 15637717129) (lf 15637717129)) (node (lf 133055538446547) (lf 1044940129527726140) (lf 133055538446547) (lf 133055538446547)) (node (lf 141303956283625) (lf 7231952420594004721684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805715085) (lf 9150404799263056248856) (lf 10805715085) (lf 10805715085)) (node (lf 4094107669) (lf 1004413776973873164) (lf 4094107669) (lf 4094107669)) (node (lf 778331) (lf 1062972122370768988) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 8707709969688055742500) (lf 1007711) (lf 1007711))) (node (node (lf 828746454143238280) (lf 123157785346106) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 1004403882979688484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044900) (lf 7453313342881852227592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 8560136024794692288562) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 136352327729216) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 1062972119015325738) (lf 1630405) (lf 1630405)) (node (lf 16175194349) (lf 7453313345080875483148) (lf 16175194349) (lf 16175194349)) (node (lf 3457357) (lf 9002956967253887303740) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 8560280150977884684358) (lf 1409359877)) (node (lf 4362346513) (lf 9298140911126400680014) (lf 4362346513) (lf 4362346513)) (node (lf 128656686538890) (lf 1004423675128807474) (lf 128656686538890) (lf 128656686538890)) (node (lf 16846332147) (lf 8560199054298754662412) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 123154966773776) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 909832137216704520) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120885273) (lf 1062972120760156228) (lf 8120885273) (lf 8120885273)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 747678908379611156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 8117197971152999383048) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 8707908128071660404772) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 2031736) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551351550138) (lf 1044957720103157796) (lf 138551351550138) (lf 138551351550138)) (node (lf 7181262891) (lf 8707854069482969071624) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 8707854092572713254962) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 1004411580903374904) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138555110105330) (lf 7453223277486374420500) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771571798154) (lf 8265105194513416765456) (lf 85771571798154) (lf 85771571798154)) (node (lf 1581201) (lf 1098953083654496264) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675210) (lf 1098987173548294214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 8707610890496253411364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691175955) (lf 131951865233436) (lf 3691175955) (lf 3691175955)) (node (lf 8120705081) (lf 891817739512496148) (lf 8120705081) (lf 8120705081)) (node (lf 15906709733) (lf 9002677715489687502856) (lf 15906709733) (lf 15906709733)) (node (lf 17249018049) (lf 9002857875967457067046) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638229) (lf 123156980039726) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601592) (lf 1004410480183771174) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135039063399416036) (lf 9002677717688710758412) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391803) (lf 8117450199120411656248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 15637733541) (lf 105014367084580) (lf 15637733541) (lf 15637733541)) (node (lf 1843345) (lf 1099000916973879352) (lf 1843345) (lf 1843345)) (node (lf 9150697582724241866934) (lf 8560054943508725055508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 123155503644696) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322962) (lf 828739303625916428) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218715) (lf 1004423677276291154) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 7453313358275015016484) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1677893641) (lf 102266795671606) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487979) (lf 1062930883168428052) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 6936777487219280986120) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8707908131370195288106) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 105565599039546) (lf 270359) (lf 270359)) (node (lf 1468229559387799623) (lf 1004406082405629994) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040943791) (lf 7231871351402665394188) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 8117450201319434911804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10268844169) (lf 6715299469142098378768) (lf 10268844169) (lf 10268844169)) (node (lf 15637880969) (lf 860280996443275272) (lf 15637880969) (lf 15637880969)) (node (lf 1089990970954113170) (lf 1098983325056270396) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1153058410315284712) (lf 8560117993903508357140) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1204243) (lf 8265006119719660945432) (lf 1204243) (lf 1204243)) (node (lf 7852204053) (lf 990896930777956364) (lf 7852204053) (lf 7852204053)) (node (lf 1827035) (lf 1062977070374420584) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 8560172045895129923620) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 1572928) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 882795693293994020) (lf 1548349) (lf 1548349)) (node (lf 1621361844068098148) (lf 9002839845076273135624) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522845) (lf 7453367409167124955186) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 8265123235300205346880) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 860288695843356722) (lf 15637995657) (lf 15637995657)) (node (lf 16175177961) (lf 9002839847275296391180) (lf 16175177961) (lf 16175177961)) (node (lf 3457359) (lf 8707908141265799938108) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p34611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fc09b512b876644aa89dc4fd2275443e280910ea25b0ed4896516d844243d2860c7312181441e2cf9106a1d718b487550bb875a42ea848c03d2121420e1da90829207138c48142b787720ada229c50308a512fe27f84be864f0edc193432b876e0caa196c3b706590df61da837c86ef0ed41bb4375876a0dd224cc5010931125e2808496892b140424a4325876e0c92194c3b70651124628084908927140424943d387660f4a287c4fd0a1d131e27f84c6898713fc26144c189fe1302262c4ff0989454e1a89152a11b14048465099876e42628b5c04120dd45a62a0863ca2cf073409847838f0607c28b2c02d07ad458e291863c8f6f21843db5161831a07428afc2a922bb026c14b515b846205e28acc197026d455e02a806108114556030857107e9035606a80d10031454e1db865302920ca28a8c69909c61b92417c215070606040d5477f842e20bc0d587d50efd453e34d83768bab175c2ea8526a29b0edc0a48324a297452c8a681a3034a34328a6cd39033e347a8a5cd311a2a06846c24e23884e10d471151498dfe1c1c37051458c5a45128a3c5010cb20fbc24b5145823a11ea8a1c40908860fd28a0c039211144fe27e82310e6e143a1bcc3b506f144f60f981fd02e144ee118850ea273010c1ed5131a26208940fe81d4a26f044c23e513589fe140423b51338ade15ac38d5131844a05c2897c11308f544b634d8378a16f1cd485b512b8e720f4a894c5590096449e2bd912580da448e41f875d90461d72890c0c705490dee1da837aa23f0ed434d837aa23b06340eb511b8b62028c14c51198a9e08f288bc52f0af544562f185df0a4d129e24184a69c53022c1444e21881211241fa4e0f82ca057c6d64e0d9c1a388470784271c5138867068e21084a384a72ec52f07ad38862158e0c9c3b11142114e0d9c4238742188e0c9aaf355c0af8e5ca22700fc09651118e0e1bf4343510f82961252886c3b50c3e188c1be5013885a10a4809510b83e607f40b95109876a187c3118376a20f024414447df90461f7a3b9c1f303fa05e2304c8230ee517ee30485fb0e35441601d823ca2071b7431f51018fc21dd63e38774a1ff10c42198d228d4f147428f86a6a1fb0ecc3a1823507a543ee2e783b1018e0a8a87cc7210d1a16e426886bb0be2212e434886b109543de39283c0a1eb13d43968508a1e7435c399871aa1e3140c28083f4a1df0adc04e80d9083d43b62dc89ac82f705ec29d8537203105ee78085331e0505de0bb81f502f543ae08e847e862b0ebc18a50e98eae1f62860c3ab2181439e02d80d907e9439624e8914a1c7026420e50e1831e062c20e50df8a02172400c8189041d1e9e43887a68ef321ac3bc50dd845e436e0a58178a1b317cc3f7c7ef0ff5435e34b90d58d2a149a061c5a90bcd02fe05f800f0185434e04c841ea1a316b420d869d0a4d433e0f380e4a19b1a6427186e6a197060c25950c981321082863c53f0b4a170a862c4f50446430428490c38fa220ae416882aa183088c1e250bf807241ec00c50bd829208bc1a48178a1771a4c0c38362a1730ed435190b78baa1c6a85ac62d023a0b6a0edc61d0a4e193c32041d983b207cc0ed50b38abe013c1f250b1845a05e2857c23b215b01ac855c78f0eaf21943ab50a98222429e01c81c902691a2607c80bc8d0b1a2437f8684a14b1cd437050a38e921f5a850c03101e202f284fc22f02e9427611281748fb71f6c422c85d1089426e3ca823aa13319740aa8328a12f1e3411d5095805214f411d509382d6059c10750918a3e0f6a847c62b0d4a0b72846c65d02aa12523b8c8470ee1422e33886770e3504de34c84c2826304dc0088130a113025c05c5087a10e05b40965087a0f6083c0b4812ca10b16c4051841ea1071a8c1bb5081812e0a9c14b507b821e0434107479f891e197a3ccd07b0f311bae28185e508a51ba637486fd0dd51d4e3a9879ea0ff1e743f5c8230fd51fbe43888488fc7218c3f747498e921f8a83ec7e320f7218c41c47f7909e1fda3d0c8630f4141e600b8134a0ef15241ed47f18fca1fc2405c14b041d1d3e3a7880a907715641f1474d8e9a20ea83ac57b0a2a18d23f2c74d0fc941ce2a8823ca0e31fcc42e88088f3721943cd506f8a9a0f6a836c111026941ae4318798a0d3156c2bd5067822604d2832c8290ecf213c3b345c9829e054c00c45c58b9214742e2415182a2053400c49d1828e051400c49038d32063c26148f7818e039a1e1c3ab0785191608882da8c7f191428f863e91df23dc4818341066a23ba481c8f713a20ccc48148f7867e0cc419e88f6a0c725fc1c08974a0c322ec45c849b1169417e088905d8c460b6a82dc1f503fa075a82cd0591f7e10a47e55059885a10cc7dd5057844a05240bc50558316063c2105053a0a63f3c21a8fbaa0a710bc2148fc2a0a310d47ee504d83ee07fc0eb4e059c0a38242198ffa9c0b10d42188e04a0970c5c1ad5049a0964134824504f9bca371c1788e0aa09b413477c82e31ef5412e82582f905c20bd476b504d85ce0bf47635049a092412e82582ed06063b12825cee905d23db2824ced91ec20bc47db504780b2017410750458e061bf40cc84c2a0870d340a48176a08300f41ed503f807204d281ed03d207e00740108da6a07f40f469380271a1940f600f80250056343a81dc2230781) (ReplayFast.packedGroup 6 0x2d9c01f870d0e0a0ecc11e854b17920734370839e97932f545e0c2ed176d2eee53c8b67159f00fc88c4a79a4a62ebc17782e305d20bc458e8bb3176e2f5453c8359026207340e48bc9159e10cc8b58bba94f3494c5d782f117aa0ba45db82e317660bbc58e83b707660d6c0b78a7900422f043ca823b0a6e49cc5e84bc1a4a62ebc1778b1d05c62ecc1d983b706b605bc53c80210eba1f7c5e0923517752f069298baf05de2c741718bb307660edc1ad816f14f200840ac8bc0a4e71b6c31f52718c42479a937c1cb207d49b636c863e978301b402583f7178149ae0e9839ca4d30ed41d9839ea4cf025c14952658cc20d6a931c7050e26153433f52618ab2012c1f2525f810a05e292ec559222d496e1dc83b30589496630c810908e1495e0898132a4ab1c143898686a4a70ed41db82d9240e188c58e830717a9494636d839ea49f188489b524d8b9e17c28c8c72f043e46428e2c62b2389492e05882130359492637f8496a48f169c2df5245819e4722921c14b02e549060cc86a5098548fe39e8682a47b1cf491d5175a2ea0f1291dc22b0a1d48e640187d302ca430291bc22123bd48d629e83d6a46717342f850bf812e42fa4d4d0ed135148c69188fd70cd240e2918c6650cda3f6a814c49f145112660aa8498a00f06240e8411b9c1a218480384352051045e08d8117041d48be2dc89b091c323942dc88e0a45b075c88e818b053148ae26a84d7128548a610d838f0e4a0cf41e05227876a06341075225831a0dea911c24b056d192e0a1864aa44306fc83d521fa40e412290ec0410265486e04b85a7052d474e1cc91d2a2e7088c8b9518b8d26462a90cc18d2259485e3118640a42b07fc8af837aa36b084c39080b12369433e10987690efa433a8d6c0c9042646b4832d06501c9411637e90448f0b1e14072520fa41e064c16b521380920922907d0b5241e0b62908c5af0531483e31584c2a41b1ffc414520b859242ea904c2c906c5481e08882d6a40b055424b52038296125a8eec21923b9014e39180528c97192c18a5201802a04b28ffc781100547f603280e6a35301242ad8878a08b06648d49044a3f71ebc18451978512012400587a48247048c8cb51f98e9a1f628fbc70d0dcd47d601e9076a38f0ed48e351f38066014400c51f1831e13840eb51ef8a3a149432051ed858617128f5c03523d3152c11e51afa35e10f28f3c5410c8147968ba90c0a3c70d2487e51e18efa1f428efc0c901c946868d083d6a3bb17340648876a36b16e48da51db8312062c00c51d98c4244ba3c2c7670f091ff640d87fca3af0d4c87e51d58e86143a8e9c18d223d47462a68640a39f1bfc38386e6a39b195438d51cb881a47262e9843ca38f1a7c1bc91c58c4e1c6a8e1c5d305454706114911ca37f00fc11e51bd8af646ee3a6878ea3731a8c1bd51b78d32137c37351b5818e173c43b51b383fe447a8d8c181070606b28c1c391230546be83a80e4a35b13643918508a3370e448cd51ab826e42d489651a9a16a0de28d3c5a70529202e280880aa34b21543e551a3825604a400c512184464482421c74d108546863cb87e089671a4c20684b2a33f0544195519d819e10fa8cdc21509b244828ccc6a5098d465e0bf81aaa1ef173487b51958a3e0b6a8c9c039017546461e1917501c9463e42985f0a31b20643bb477b835a1dec072518b830e12ca8c4c2d30649461e0fb820502e546160a4832a80a7014c28450cfa19e06b28c1c725078546060c784c4a2ff173421e517d8d1a12ca8bdc1990d4a13128bcc21522ef1cbc1e151758ed21f428b9c7310785448639883c32187430c28450f7819210f2865c84d0be5431604c80c0a16f1a6426248538fa6214a857c5091056214283ac7fb0ec540ee2e982a4a027084c05881ad01d21dee3b3877a91ef1d3c3ee46bb840a05e2029c6bb10aa209a028c05100a6083a43cc00b0f0d21de07285f110eb1dac429487387d2125a438c0c901cd21be08e862d05b921ae0068015026921a6296907490cb0084857486387564312430c42f202521760118e5c90b71a5c85b484f87624482416c3ab21ed208e27b90ca878b0eac1e242a387620a8a40ec21f11ed142627a8508854b0ec41524313875e0c4a3eac3ab20750f061d583c0877f0eac1df43bd87560ef2259c4f7096510f627d843c8f031f543c047d38faa1f4a3e2c7d50f891ee63ea87b88ed71f543b541f1905a07c23bec82d0ef9200641688008f8f20b440e4769905a1da23cbc7c70f2d1d7e3e3875e8017208c005480d90462032426c84f10991ffe42787fe8f53213c3d447af90c21eba085c86b021521564358868903721ac40d47bf90d61efa418c87110611d464388750903321c440c47fb90e21fea3dec8710f791ece43887b2908f211c42d4821908e208240ac84710291eee42387ba8fe721743f9476190ba1d82409c86510251e2e431878a8e8f218c3a3480590c6201237dc8770df520de43c86fa906b21cc37d483390ea1bea418c86f0df5186e42a861a8a3320cc28c478b906214623c4c8370a311e1e41a851883e31e240f847858f0e07c23c0c78b03e11db63c281f08ea31e040f8410b8eda042a005c75100151d2e3a5800a8e8f1d1c00551718886108a8b7c04107b50d8e1d68362888313ec220443f89f610fa8acc4ff22b1453e1da914e826f)) (q (ReplayFast.packedGroup 6 0xac8558a6ca553188423d52a785fa0c1c5974a79866e224a01bca7904ca00da952cb6f17762e3a951d0e907ad3226045808d17c2306c64452a180460f5c874806a806f29e412c8036a53f008c3f087d90ebe1d34036833b222d4a7633088ee80ab16642e14037806e015494dd29b0a6214bc5be529b992e14f45cd4055806e015453c476d8f6e1db294cc5210b7d4a562f485c299a7151c66952938a3614842e1483b8b4a434a02ac83b00a94a26025806c99a716fc552c5250c7920ee9498cd316fa302c41d82e905de0b8c6508c61167230dc2a386db1549334e9499289076e0ecc9488b8316de334c5b9826714e6008c0259295174e184c1768b7924d21aa41eb87e10fba1d7c423806d0c6a49960ac9264a52b4a449498b6f19a62dcc94a8b1705d62de494bc6db24d14a569448b8304ce29cc0258023173615641038713092e0f5c3eb874907ca120c8ec8b8e99a70ed41d982e705c22e9c9288b78954b0edc1dc86430c7e148c12b83590f0f003400a813280ab0154949883b0f0e2e6c1788c228f0f4a4c9448aa517062e845b786130f0d2a9694982f105fa09845ff483b96fa0bc4605478784c629cc2ac84271712306c5b5859d19a61e1a02ac05510762a92608c04b02ba01b241dd289182232d49498b6f185200bc11d883b04c62a02949c3b5076e0ee48d7c2d905ae148c89cc01504ad32d61da83b719422f446054c11876a0edc6088bd1197d2a961da83b71a022f44611405580aa325c5cd8cfb04c62ac45528c83886a2c12552caa5084e3332552d289196a012c01783b70772320c11d800d0f1a095c3a48aa4990702649448cb5009600bc130823b189e1e543ae806b00da03740ae843101762d5c0e58cec954b14842aa90d308760f8a02acc83235e01541318a9280ab01541318ab680ab109c89c8c1b00aa16749494055884e44e402a860f0c322a9289cc263153d2a961db83b904c62a942188435155644e45334055805e0154655878880ab4a241db83b90aaa156412b805515314a4e1318a7ea35f320c1318a7299074a248d78c8317064a4601791a1a34208ea8d7cbdb16fa2e842138b890ab2306c5b5859d19a61e1c3078619171e0edc1dc8431086a2e545649139896a026423e8421002a148412b4cd380461f7c1eb483b804610d4213883a97b71564025802117b608ea655c797047520ee2ac804b0f1a1e543c787490eba1d3441d806d00d615e410c80c90bd646ba60dc3b5077216c4051829a97b71e343ca878f0e921d743a683e500da127c2bd403794f24a241da83b7077200dc28d85290a3a147c2a885430a9a152412b80470026005402a829b05be4a3c5ed8cbf1a0230bc5d38d0717f21564010859d04761e343a4878b07ca1864240847b19d12f6e1da83b705be0ee414d8cab18222dbc6118bdb18521564010859d04761e343a4878b07ca184460d4cab876a0edc16f87050e26184c33f9291227219941da83b905361564655857b16d6334c41c529185e22e6a669c5590e921e2c41d859f0b3a10ec20f8cd2a51f2af453982f115014a368dd8578a51716743c54cab876e0ecc010912902b205941788caaa2732e0c60882f1197d42ae010801f162d32ae1ad8bfe97db095c00683da97cf45bc0b94037806e29e2591c3e50a2a11c257cc74f0fd12bbe855823a901b14b4332912881571f943a54037a512081c1da81f9076e1c4c1dc913907b6003400780110036010401b803d04ae148429185550b0e0a6c5f3841f08421164256849702e611ec0558ac315f22bbc533815f0906242a055c713040e125c23d83b5076e0b7c40680ab16ae29b458b8b2316522d2c298804b01160424945823a81570ed41db82df0156022c9488a8105de29ca055c47b14fe2fb49488483015622d2406ccb5167e2e0c6088cab0a62040430c823b08e620343ca4be7876a0edc16f82070e264a34947808d252a4a4c9488cb517ce2e0c60885310b3e08ec24b878d08f61e2c30c8caaa5270ed41db82df040e1c4c5398a7f15622a042cf8531092e08ec23d878d25262a9294ac3b5076e0b7c103871316ae2c5c5918b290a62167c24b823b08f61e345a592938c321e2a948c04b076a0edc16f929116de04043a3815f0eaa01b2948c04b076a0edc16f92910e921d1c1f281030202306e240847b18354a463c6823b05de14c4611528f968a2e241778c14a51b2b0c56b82ef15914a2e0058794a5130edc1dc92878ae2018412b52858b2219fa941c5a521914a061dc83b30c0e03e4162527f82ca01b293ec54322dd49ee2219084a4f3120c51652778ab20f7a93ac4b5219149ce1c1839113cd494e30085c4a34f073c1da83b30dba0e8a5eac54d20812f26310863a97770ed41db811d0c5a0b7a5dbc5a50b7d211642285ba9767182c1624baf876a0ee49334b67876a0ee48d34b1d83920e7253ccbbb163a2ebc5dd8bb714f22d9c10383b50e0a07e410083b70e260ecc9348bc904e209bc136817117660e7447781d30dba1a025e4c70d076a1c141d99105073a153c0e786e0976f0ed41d98bc9073e2c745d7cbb7076a0edc5d74bc9963a29e45b383b5076e2f245db8baf860a0bac5ea8baf17a3188c16c4bc997820ed40fc820107661b7c9354bc18a9644125ddcbbb17aa0edc1da9207175e2f045e483b507660e725e4cbbb076e0ed49038baf14f2) (q (ReplayFast.packedGroup 6 0x188c16e533b8dba13aa99cc4fd09fe13a299bc4fd09fe139a99ac4fd09fe139c2748cff0e161c0c0668c9b266633442178b09039e2f54371533389fe140c20e841b001e4cc628e83da819b2f9c2138cd08197032c0668746a65f211c31a532d881a241a995d1a50d6d4ca62a79104a63b13f427f931ca64f140427f90eaa64b0d941ce5323a6124c8656786e0a63f0444099531d921a243c26788c4a637188c321511385ee0b8417a8b5b184e444c5cf51c3819e470a985c70b0e0645bc0e6916b0a921b8a040c081041214040fd890b2616326c2018178a6174c2c98ccbe719a14c2e27f8501144e140c2068a0aa2034404093525d894a27b640987d88103020416184fd0a0213fc28189ed142e290c2068cd1148b106c20e8be70a3a003c1ed8c9a93db27b42808503141527b692e808113da100c64d8be719a2109c3038cfe93db08240fd8173148a33c426589ec948b291464d8be719a210a45849301839602fa5f3c4ff0a06438c9838b09086a33fa522c4ff0a0627b48b7840d0a3a106c668408189fa140c232808113db140427f8a268103497410484fd0a0207ec27f850313da285c206808119a1286698a8ce293db49742818a190e5a0cbc2808a450996218c1a989ec948b1cb42e685f310a220ac52284cb0a11291639685cd0be6214440081e1081a10f250cc20909fa14040fd84ff0a062864522840d19a21194040d0e308364c1c0408b090a3a33fc21a8be7193549b639783bea4bb140446d50cba1961f3a8eecaef00e119ae584852f24ba19b4570926d07ae2c243368ae10b6a09e43f087d90e9a1d7c3eb906b161219ac280850314d64c048aa8af323ba4a22980ca6b161219ac569855b0092091c2bc806d00d6031c2e7816310ed49b60178023159a09cc535525da6162c2429787030e22497441f87df07ae21740178a6b159a4c1c980827316061a1c936530b96122c54332852f24ba20fc3ef930b07ad4c5e28084ff01fe040c0808afd15b618b423f53118a0213fc98851138222444a98ac62122694c4e0e884e8a623044c23c530f839a13aa8eec7d90e9a1f843af87d70e921564963804b0af24774035530d95e64554569530b805e00b45668ac72613152c8df530789fe140c982c5a508354c0e27e84ff0dbe139a92ec52f0a02140c92e8af322aa41a45695301884a10cc57b52ff8e6e139491d52fd8d4a06641bd52fb8a220f5a97cc73b0d0d4bde1a6832aa5eb14bc95752f3809e091a3dfc7bf06c54bc697882f105e6349a978cd2d060e3502977c52505314bb63328634a52b169c94a52eb8d3212fa974c5a70b8d4b9e2d385c2a52b4a542bc52e58a6208ea971c6070b854b862d2841ea5bf18d42dc8576a5bb16c42104089820e02243a352db89ce063c27852d989ce13c496bc18f098d4b561ae82dea5a736a4968c55b0092091a963c55900960f8a948c59d1c51494634d86e2a34f156c90951378ab215ea3cdc79b0e9530a618b82da8933197424c4c1d804e008468b4bf980722fe409a4c158a7a4a425aec79b0f1d2cd63108b29896a44da56bc7310a112b0e58b8ac30536302c1778b3895872cd458b829b16522b0c14d82ef15ad2d2e3a887c8968b03e405f4b2996962d145948307185d2d2e5a28b4a96a318048634b4b85e20bbc5b14b45968a2d2c8d3842516a12d2e21382ef076a0ecc9288c28968b2d2c60a82ef16892d2e5a58c1d16ba0bbc6144c1d8db64b1a5a5cc1d16524b3c3c6880508622d440e786dd09de12b425a8b4b258b042496252cf8a7a00bc11d4c1da34e0bbc2188c1ca58b18642394b35962e0a6c9628c0305de2cd2966c6d92597151c32152c5962e0a6c96252c982be01b2963c5470b4a171a962c30105d22ca2961c6610af52c5e14d8b1716f22dbc1db83b325860b241c089caa5870ed44ba4cb58e560f1258bc29b16de2df456483b507660e7c1ce81c9039e2c5c65a8ba10db64b0a65ac70d0e0a16d465a86e0a5870bcc5d34cb5876a0ecc1cf86dd0db62e542188ba09777110c04c84b508392e3e1af895e954b14745524b89822649ba481c7530fc11c6600880170d110e2e1c589de85370a6c65a8ac917760ed41db83b3240e0b6431192c3073e2e3c38683b50e321c141d9839d039e240c5ca86e125062e242578998a5872e9c58b830516f132d61da83b705ae0b640088c5b8a3e08f2597d06b048d0a6e163829b0a7a14ec65a429ba56a0a6c5978c5b060e4ae46804c5b84f60c1c62d52c1802602f295fc19b017d4af600892a7802e02ea62dc3b5076e0bec16c862318b52cbe5ab92a704f62cba95dc017002202f2953c3b5076e2f4419792a716c54ae61da83b717a14ade1838cb4a56b0ed41db92069a0f00dc11f828099d30124036429b876a0edc90392b705362b0c01780370ab60edc1d98ce914da012442e87d70fc21f64835875f0e9a09240369117066a0564330835b165d33a601780370ab60f5c3ec874d256a15e266cc01117f3005c07c80ba85374adc01780370ab62eec1da83b707720c1c16b82d901fe005c30785250c460a6c5888bf919d208ec3c688050f1611cc2ce859f095a341c9418cd8a56f0b1c1da83b7240e32d41838b38a56b17a41dc83b301e20b12959c0f924b54ac603591230af14abe336857aa55b4ab4011801d15d14ab6549802914cd4aae2ac8578a157) (ReplayFast.packedGroup 6 0x2f7e5ee8055010213fc28193430836147421a916f004e14c463c8c91212e16743d0878b25221864308835d181e4cf46524bdd80aa4cfc62d8b25267e2fdc5ee84fd09fe10dc2748bee97bb4cfc5ee81cd086e2fba5eed33f0e16080c1bd8bdf06060ba45fe933d17b931961628261056d316e983805496b7151c36d931a937f044409640cd87f22e1a02ac9bf16b6015462d8c65085e316c5c68c6f205210d40668c8c98df13f427f8cdd06064d046374c6596b601546328c5b1a0a2d6c02a842f18b513ae0cd84ea9a0b10d46464c65807e41ca62dcc5b003a009c55d826f1749316e6828abb19ae0204914808d04121c44632906b24f22e9401f826d04b231641958bd3234e1d1c18880ff185a316c16d5279a45202342988747047603fc3ca875d260601042148c9e98cb1e3493c9229007e09b412c8c5917a64c4c07f8111001630b43ce8c64a6271d54981d229026605640365279a5ca2e92682c2090e2209e462c826f04c62e941958d0520be0b8c61652298a02140c025804923ff32f48aa8bd2a053073427e84ff2675341662c82fd1a1533fe27e84ff2681319618891a69833156c2bc4055937e2d6c9a7808119fe306402a852f0a5a2e045678ca4983300a400e8b8104de2a5a02ac9bf16b633fc632934f010240a43eb8d05269610a465c8cdd171a3064309854b0c0e01543c551a199d6199c62251138b4e0a62814ccff269e0f5c682d309170133fe27e84ff26a633fa655c531195533fe01380810a624d3c67f91a1194933fe01380810a624684632934f05e2303a678c59f0f15338e2ad855919a32da48aa8b8698cb4d3c6329309170210a45c64c6599864d3c6324cc38c464b32632c08118ca330c2148c4305fa3372661cca505fa30ea632c531004e08ec3ca87df04f209846328c8d10ba2a8a632c531004e08ec3c6906b264e10a46528c9118f22a5c5df86110f16469c2cf830f17ca481c1b2830318c92d6e4df8b49014e10bc9a48b60946b13f427f8441019926fe05381fb040626fc5ad8b5503a628d2613c5010a06156c2ac8b2122aa2d0a51acb6501021c0c27e87110cfe199451a8a3b099e25025adc9bf16b6309c216808119ba33443328cc299a31c0c388867e99874c44663850107ee49e46544cb98a02140c2ad8559178a45546544c9ba3fe10f263cc5010a06156c2ac8c53977e45546434c2796b626fc04087030e2219fc6138c8d194a199451a84af2622324251ac4ff1469309e2198b5a97cf14042818bd922aa330a5cfc403155d2d6e6658b9f269e2d6a5cfc42f19ed2c2628085030ab6156455acbcb22aa32ca4dfc9bf22d62ad45848b5b885232525a5c5010a0645545e583fd00922aba584c42d156b332c2198c8c94cb0d640bc4a0b854e095a4dfcb49085a2d52355c02704751a3608882dc8a0f153c01a823c896313fc28190e2890b1d24402847108de145420683de82b713f42808a44819b2f5427e81fb040613fc8b59312810303340ad8c9b010245ac5ad408182b6326c55a808088d713f427f84418dba139a0adc0cd0882056c016802f16b62b3c5cf44418a5214d429e8cff173e09b46298441184e0b949848b5a88830334040815903f6080c3118643259a2f0436d8c7903ae444a106c04f0abe0f8a0adc3d70e221c0c0ad84fd0a0202048148a3b0d0e140c50780cd262a338c3eb84ff146228a423580cb090a120c106844119e21b6499a4441895e4c62106c4fd019a020428185011972455450784ff14624c546718a650e2a08342798a3d0d1a4cdc67884af19a24cfc15b89bf0ba6110440187ff0fa61bec91486ab13e60f1c63c415b8fae020438184fd0a021c4427f849d0942289c516868702b628bc26684e719e1056e1978081093a14042508a2d09fe289c2818a0b043a2014066931519c629942798be708e2032c30c8c2716122d6c0ad8125127234141bf86dd073633c44f784b10a0e2d2c1e04d05819a07ec10181d526964cd2584cb0901992f9e066931519c6040c0848b5b184e2c261a7905e819b13f427f8d05269a326c5f380cd19a233fc212842919e24c0c584534d89fe140c9a88b0921c633449aa8cff08564d346785355a6a247d4584535181024ccc668842f19fe4d3c5ad8ab58806057c55a5077807a41dc9a653459422127c505530b8a0213fc23c9135002a148c8784a45894240a2040ca4519a24d1404084271935286602b90f0810313f427f8a1909ce13a49858080a69b1c2c38184fd09fe139c27481cf0dc528669a68ce3143234149a285b5148a3344385870309fe33c437084af0d5a28da040d34d19c62364040820903f605cc24183f919714d3698888d9041207ec201817294332864040848307ee32e29a2c50109fe4d1467190eb26224c546138b5b05e634129a2d345161233fc27e84ff26a234149a68cf1260713a498181cb18f20c145ad534da6a229146688081095e4d329a8ccff148a3344040934b19e2120c65c83f726a14d4e36c84e6a6a3109464d534b8db24cda9a2ca4519a233fc9a28cf126964d3c2148c9aa69f15248b7534d89fa13fc51887030e2219fc24d8a34a697029c9a4c4fd03f6080c27f84e9260607429a3c3c7074d4d16522842d19a14d0e28084ff0a06107420d80170a4a11fa522c4ff0a0629129a0c1cd09d14cfe27f8503014616c4211533d8222)))) (q (q (ReplayFast.packedGroup 6 0x2ed25d8c5010a062ec2531c5590ab615d402683e3129a12bc3c482e305ea304c8548c6a94c314042818a6322aa298261fc3e30f1130b63ab876e984f099c5e14c0f839613a25fed31112992ec6609915517612fbe2808503178e45546574be584c62f0a5efd0f1008e01b254ec5010a062a748aa8a7c976b2534088804d095e0bf448c8a4714a709845e14a478a02140c8aa90a7177124662808503187e45545da4753848e27741f180810ab615643c48be70ea60bc45d847538102140428191550ab20bc460944af8a02140c9864247809a02042808503048e156c2ac930d0102091c2ad89dd0ab22f9c257894d02222464853870b04060dec90383170ea52466040855b0ab22f9c2d38919012e0a641b287528cd705640994247810212bc4a6811113ba01343358b150072291c5ec813309fe4a0c66e853102b205bc5608021009201b43aa906b048e469c14e830f0c8a486c3078cf117f9291e27f928319ba00e4040853102221c2c101823f062e24645f38645240e2ff41bd860f0b3e0724133878b025a2b043aa815900424a22335c2610cd5246618b86450a4a4202335c4af129a0134040866b02b205bc48c8a470b4e486c04b829d05320d943a98a53004201240368247169341ac3aa4a5386062a42523c34d02221c2c1019207214e0dea48cc53115a629ac3328b488ea70c0c5dc466b929a044402687530cd64874576475382221ac601c8132895f2534088932713ba0f8c02680810e161c0c27e850109fe2b345d58b9300724a0c5c687890ea6169c04b921b05320a741b28b7b21022da45ef812d03962e6437284af0d62291c529849d12312f7e3c4852d02de29dc33280490af61e6412347898a02140c671475389fe4a0c5c68b6d0b3e14b49938b930c2204443c48753214e0444385820306f6481c16e830f062e148c5b48249008e013c8788b8697bb025c14b4b618b4e42024eec04d13ba295652d8a54969300840249126967b2cf417182f5180d2cf661a82e918012b1e3af87ec94ab19ac57649dda2d625360268ac714aa2d844ee894c964b1f643a692c2952f151c32049dda3ea277459e4a5b89fa140c3038a2493bb13fc9418b49084a4d2c5aa494d96ca277427f804d158e29545b09283169202041f18b1b0a62309c54b8b3d005e296c28e83d70fae25343c54a5b963600bc5b289dd0a620f5c27f9283169214c461387d70fb21e2c3a6859f14b62c9254bc04d158e29548fa8b6094b714c46139294929b167c592809705320bc4181894d165929561f18b1b14b629545b289dd0102309c29885190e9a013456380f901020f8c58d8531184e13f428184650cca17a42bb4a55809a2b1c52a851d0a9a2cf454b842716912d0e65587e0952f13fc28180990845296e2cd859d16924cfc5924a55809a2b1c52a90411679295621384b1169125361b28b3687c72534994826d07c5289607c846493bb140427f86110c262d3c8758b2c87c702044ec894d07c61c0c388868116ca2ccc33384fd09fe140c8718b49178227740e784e893bb2d845b2870b0e0613fc2818b370dc61abc512840d14a927661f1894d03964ce24a6c3e3009a2b1c136808104121c0c3888ae104b20cac569894d0d022c54333894d162a00fc4ec831115b6044409a81cd05f22b9a4a6d02920be2b9c1708ada8d6714ac94543e38e161c0c1f18a5b2642296c1f1804d129a09b43598b03161e1ab45678b148d6708243888259065600fc38181fb223246fc28f86b3007e2a5a359c3d313ba342c67c86b3190127765a186ad0d622c3c4ee8c7c96872c0c67b86af18ea27760e483a6929b296c01f83e3009a02043818711223209b4340894d19f231343338259189a0824388832b179627741888c1f164304448ca91be929b1c4401f826d041225348df851f0aa209641958a97161e10c45764a978e16080c0e483a7074a0afc8c99089002e296616d837c929b1c0c388803f223209b43408081129a29649888b21152e46845204a97895e020454b84b119b92c8662284b1095e310a52cc4ff146d253627e81fb040613fc58a8ae103ae199c52c8a55099e253252dcb5507c62d8452d8b650d5a1c2c38186e101021c441368b330d022a5e3338a4094b701349948ac687c701349848bc1158d015630385c4809b0154983805507c601349998435167901361f1804d00aa296c99984351701296e04083e30a56015499f84ff0a064ccc52d931116422d0c5f28c791922167428c87e5083a106c009852121e2321c24183e52166012c5df825d152d16de2db8576968710d41f14b21a67e10d4988870b040632443088619194a303c814837b2679296e9998435086e32521f1c05516c201345d284ff0a06106c28e91be809b01540408c5b17ba01345b0898d07c64c44673498d8a02140c2ad855923fd0f8e27f85030a6226341f18599083526360138531212d1bee00b812c87c71e843c58e290c3218441ae8c2d267a342a026cbdd00aa02045ef8bef0a0614042058a5b184e2d3c4c68b2122aa2d0c045802709e61674298823b0f1a1e3c3d087490f161d3414386170c2a15e42f585ed0df61ea43ff82a5248a01341f1498d8b3a022c01385310a0213cc27f850304761e343c787a10f161d3414386170c2a15e414f82a10bda1bec3ff91c9131e11a44c64bf7809221925f7d34300a9) (ReplayFast.packedGroup 6 0x48160178df4965f2cbc3c6484587321b9a3c8c8450f2147fe2af92f2a3e340ac7168429202943c608c90f0a3ab045c23e51cb9a7a0bbc6b64d5185de35428e4c23925e234fc1778d6e949b00ac11d491d94ae247424e8a4ca363073c1d34f0b9e1638f41798ecaa1df025487751a19e0237542148f10a24f449c51f519583320df2704ce091e223c042128f1aa3074bc46a751279222128451c50f186ce0b7284bd09712da0cc44c348db91be126c46d50ef836e02e27f6c0391fd942ae3ce87eb216542a6217843ca14f1d241f2509b803e351a84bc335067e2582840c1cf017d41de83d812ca0cb448c0355019934218cc4cf4fed83924a9c0964e1d84960caa704ce091dfa10ac77d4e09884e10c4786497b831a0de24b8c971071e0e044bd497192e20e244c44e039c06109c7004d059a0a3bec2178dc89a0b10d42138dcc99e310a47044ce3812e02f266ed019205e10a47184cd1822a0b6a65cc02300924b445a4806a995f089c0e84cab888a434a648c5a91c39321e1dc90ee961308845844c7d8a5e459263cc55b25e912ce06791ca830f061c2594c7580424b92637c14925ed30760178c1c98d708e48554c5b842a460a5e7c22b23e11f5639887d493b304844ec415b82b62f3a629c39f074e06341be4c45811616741434c3f8a720f5a613c4b50841304e01f8c11839a04d25f7d07b02692f9e32e92048ac715842b1871a97cb191c18a4bdf802e004407b81c501752f660c784c297a70bec17f8d4e978f07f40fa81d2978b016c1074bc38266074a5dfcbbf05e20bbc74f4bbf9cce0c1c7c84bb997723e941838e6e97730bc41778eb4976b30545744bb1a38a0b7243dc215043e086c43d4bad975a10c42138fec975b3f7c2158fdc973f24b409288fa86170b241854b438b62028c27184208bbb17742934b09818e41948b648638e62218a21fc0c90b9a10fa57ec23523a92b4e05084bb08412aa604b8298953b1c0438486e094fb1ccc33f4a3584520f4a4a2c2170355242e10a91b0918f1d243c5840f258d121e18382f316e1099e485931504ce121c51a8cde890f099c0658a7d121612bc2ba8483041214040fd8203146a45ac4a681d3090e100c0b98aaf02be231a243cb03004a02c45cf804b02be0f94563806884cf032c53e890b09fa14040fd820309fe1324133848322d6074c24384d709a6290a243c4fd0a0213fc4a284cb128d099e2648a7d262a056c0fd82030aea2bf4026812103a62a74243816104ce3112243ca7d03f61324101857512164c5457e804d0242074c1ea815b04124c740ba825b090e2e4a54ec121041207ec0b98aa902be4c7253ecbd51215298624192588ba31c2c10183790ba20df2523c4cf116d242e065815b07ba15d413184088edf188c31e45d1839245022bbc57716e20c04603457785de0bac5bd44b180020f5a0adc76f177e12c45e2857715a6056c2128bca8aef1dbc5df84b108522f120adc76f177e14bc06583dd0aea102425784fd09fe140c079846509d217a40cd81cb129a00b41eb87e10fb21dd43a685770ba2056c98a812702062f1a3b7c76f15a6242c5e5891997aa41da485c76f15a612c45e291f508562f4a3b7c20903f6080c2ba80a7009a0484485876f1795242e2ba804d0242029c485934917a5242e258842f178912c6999930717a612c45698435177d1dbe0e981a1080629f40b9815f118917463328bd8890f0bec2018bbf04ce30ea23fc7eb0f2911a600f8c108827010c83940cb9232298c065852f148e010c29483da8197032c5e1891904b2298a065c91914c615d41f1930b17de1dbc54e84af07ee291c42e87d70fc21dd423f8a9d003e0484530820909fa14040fd84f309fe140c0b9815f1216243c483890d024e11a424380cb0f16060c10b84130ba2326a531c5010a06334248cc5751232298c5f382f106062ed45d84a63923215d44a68a6322d6291a531c76f153a294e0108b4310b9291e280850318a511fe081810108fe2fbc3168bb092330bec48c876f153a00841308bc325ca1e543ef885d07ee2efa4c6c0210f1332ac420476f87fa2f9223fc50109fe03fc081847f17dd1d4e0e491928cd7072409844af8aaa156c2ac84af153a2864335875314c624623a9ca19184d19ae2ad8559095e2a745e1866b04ba1e22335c2fb04ce2462257c5590ab615543358bb10ea62f0c878800d095e0bcc1778be722321e22257c5550ab615643a98bc321e200543358bb10aea01341f1894d095e1e241748a468ea7156c2ac866b17621dbc48c85010a0615d48aa825b0f120bbc17882e9129a1d4c5f38c6b131a40a4584916b086231e23b7c57505c60b9461f466b80ca15642ad82090e0607ec38885750cd624640bc868702ca19b4489466b8ab2156c335876f17ce0c1c13687888edf19ac2ad8559264e2fbc081815f0aaa188c52983010f124ca400f84af033e049c12d876f17861d5c5ef4a538ab615649938bef0cd6040c0af801f0aaa14042818a5322aa43c45ef8c131772011c00a8755095e1d1c16e808b06ca2eb2609c55b0ab24c9c5f7810302be007c2aa85010a0645548788bdf1772011c00a87550e8e0b741b28bad012212c465c466b8ab2156c2888575009a0f8c4a684af0f12044401c802118262f9c82f83171786426c2aa875d0cd62f7a609c57507c61e242ad85590606)) (q (ReplayFast.packedGroup 6 0xf5c4f684a2a847072c8c9542187ae23dca0fc4f709f21844236541d89f213d40af84a50512506e4028810a83320543f4541782be129293bc4fb09f249daa0ac81509490a2627b84f9020611ba0c2c04b07c1023e3d0808f051206143a354138cda15faa08c01d00d5503e3c68c74a81b1fb4a05c79718e94a7e2ad80490fae4a7c8359212a79709dc2a291bf04ea05da067c0cf27951f5611187d4a81318dc31c85dca5bb0edc329871a8b13028c96e45818b1216042935047a08e095aa03d407060e0bc4732521186da4842a03ce3b05e63b22925d1c505b146368c6924aa80b3abc74c84251d49500e31486250e35500630f861d0e354ffe33d9102a7fb153c32153fb8d360df281dc0cf20754fe6327864d0a4d45d610f9174a7ef0d448c253f58b224be28bad17501cd162e16583148b07160c2c553f38d321a543838a7d0c724c641f790d68b17162c86b53f18e661b829f7c6df03a54fb631b8a7c80e3194424b406f80e2000403753eb8ada1c6a48ec51d0a4a24729f4d10b03a54f9e39e850ea7cb04ac09483b901aa083c9f1c18b2345247634b891ca237446c15b53d184c24f429f0c21f27714f7e1a69056a7bb087c1e153cb8ba649149e582a4a7b705240b853d9856e0b129ebc5cd27714f562e6918ea7a703248c852998a364a623dac5ad0835077e2d185c083bb077c0ee87b483cb1f343e487b70f7a079418a53d184c605c29e7c26106594f362c4858121ad4f2e40087aa84cf099c040518f8e5e463c1df41e783ce10f296dd2db195e13c29e4c44521094f1e00f83d6a75f17dc9d753a98a7a4ea29d2c1cb274938862da8e209113086444447298e4e1ca2985c69926154c4e19d9312a33b174c8ce53c5804630fa9a4c5370d5548a634c9348a43319749144cab8b5232aa64dc399243128ee27d8c9a9377236c4dd8a3aa78723644cd849d132d4f062d4841a8ac315842f353bf87d22f9a488c91114714ef64f9892d099e27c29d9c4d309ae28c2522c04f015528ae9d98dc6922328ac4884a07a15e291450350af8e5a42bc2f8485390a64e829ddc5690892179a1c1c38313054ee64299176a76f4e249b2485390a626d29dac38112fd4ece77584291ddd4ec68ac92e0a75f15249b24879809e21e29d6c5391e414eae2989038a75314d42978f1ea74f14c429b853d20294e9601c9394a74727440bc539b8c5a4e6a9c7c02b1a65388629a817a936726cc71050cb8e5e432c8bc537593ee23ee9ba88fa9c434e3c7104479822e11e28eac7170e2a47524a2c183099e25129d0c72f078929164fd849f11fd27260c1818113910e0e1c18924945b057c73a49bb945a1274489497790a645da1c1c38312ed236e52288da936b1cbc2f849b3a71e086c10a88ca8c9726ec4d9864b1369402e3d7830a9c1b1354284483783fa081405289d08f8b16a4222841a8f6b1ed45f247b9875a191c19a82c9106e1ee43e2886197ca07960f283628237383408d8861086e10cc80547bf809e09223dac7bf0f694e7e3ba8840835f04940d7488984360844444539d9cea3d841778ed890ab215435a4843908616ea906d20d0a114e6e08e847c915f137c3704887910e22bc1a08880910f0cf419f8886a52b013c94a4aef95de01b24e1c49d13852706250849f13814e661f68062a6a713ec9a953979fae37ec21a8fc0a72b044c097491d8c821b8248bc91d272a245c48d53958942127c52449178936245a9c9c4291d31014e2dc8052940b39141798ed48e531ca43958a04a7230bc4738538f8446085c10e88c2a713146c9c4538d80260034128815100c54e2e1758f6ca63b3edc73a82f31ec1478698e89129c4323fc108892e92ab38842b48408835f0e344aa91e1035d4e2628e85e6a70f16a420f5385812a024c1075383801a003c06d538182320d9c16b537f8b560a5a325c2c90c954df604f820ea6f7003411e5379801a004c060537780721bec0605375894227ca9b9c5ab05294dc60928928a6df00ec8444961866625829b6c8010fa142c603f8149069a42c29b5c11124dd255610a838d0781206e06389548d27148c29285e6830f13ec0c386931035247e4c5840d13310e061c68381123d4da69b4832ca5e74bcc4cd536983fa0df29b3c5a10b8120d62d58bdc9037206c41a53658b42170a856c021215a31d22eec5e10bb933c67f88cf11fc54d8e1c98920a6c300e40974981893626029afc5970d0d4bce97988d8a6bb135c284535ba66e23629acc6210c814d5e06d820ea6ab085c4445353881a326a98cc497263212423fec1870ffa12ca9a8c40b24894d363db8314a6970cfc1a088d4a3f747ec3e6534989c646029a1c017002a036a9a0c15506594cee092893ea6731c04387867ea66f0494491477f8efe1422785c34b0d012ee65dc8f0b266a3c828e4c04b24c22b1c0355183a392460a99ac2f3060e3b4a990c39705b94c760928940a633053c23e4bc3802e062c5e1531382762f92986c06b21871d5c3a544bf898a12fc0c9847a8fab1cc486187d49e172ee47214bbf977e3c2a985c4df098928ae24e8a2aa60741ec0ab52f78e2e1c54387832d06de083a97ac4d513414bce250899ea3bb00848ee52f1a0a637f46fa84271bed4b0e6d08d97085e3482953c9530686233a94ac55f07cd4a2e0cc819108f949e60108c75009642b2914c1550655) (q (ReplayFast.packedGroup 6 0x1b74626c54d0c851826012815f0c123b2c767804b090649840818c378fda1dd63ba875f024e02c403444ad983e11cc5f08413085e11ec5cc848108020fdc2568f92983f11cc5f08437186e3e5c23d8481183d30de60f848307ee3e2a605c47b090212b45cc8c0b1da112b676684ad1f11307e2098ed108020fdc7ce8c0b9f1612b6a06926088e7147c1ed800f0a4a183c5f0842f086e302c20083f71f3a3e4c7c68c27083e10840258f99087612b40818483288a11ca605cbe102be147c1ed800f0a4a183c209842f086e18247688ecd08420fdc2568ecb1816309c7674c0b820611cc57c83128c1314ac0128c750f2a4774304875d016201b4003812697c3104c090842f086e100c6a08d691aca10041fb8d6b1ac615648c1854d20de003c0088bb51ace040c2418be10c1e1494238841f100e10ec3f283de97c310dc6b483011abe2f2e36e8642976b18845ccc4b508f92df61788303060e398a5aacb5505de0c047bd4b559d220ba47394b4b846205241a6925e9673194c9fb4b2f82761db49894b1d8e7e5132581c51d0a4a190a574c0990d112ad61da81f904020ecc1ce93ef073d2abe13e8178952714048e649afa38a0b7a4afc51f0b7d07860aa865d04960cb2074c48f07e9038e07181e101d11e061d7813b0f0125460fc820702e51bce3798362923714bc95043898a36148c3214139871204e2456c7ef096522160c7922909c60754a1581d690cf0a4c04d937c90c30d2c329868690bf169421047b98b0a163429347b3976a2b223d6d303041d1e6e11c94071f0e0bbc74d474b8a7a14c47e0471f8a5e4eb2337ca2f093e2452309d22f135d17ae2c9873b069e1a1a2abc653065109068ed81d083db02140bb400b80162df40f68241167107b60058b7d0aae009c64481ed006e0ed41db920718160b2416782e3186e09ec13c8c97152601243cd91a68aaf07b400583b507662ba414d8ac3175e302c5f0835f163a31820f6c00b03da2ce45be824185de4ada0f6c1ed00162df401b83b5076e0ee44a882410aae3224013920718160b2c1718747186e1e3413d929b0475155e0058b7d15d20a6c605846305d23182231c3b507662c720f6c3b5076e257a005c00b03da302c1368c3726520b9c650400b806e09c464b855b03da302c1368c37062209bc549804904921e7457492ad1912002c01b8271192e07b4605826d186e0c4438283b70e26040459c8acf19421a04333896c83db07b41368c3683db4ae495a8ca105fe2ce20f5d07b00662fbc09981b5212507a610d821f1109021e04c90a0800307ac64a80011732118c1f1802d010214bc1eb87d7010e2f2c1338cf905fe096c626408783d6325427f850303d2021c20e8ccb0852109c0f641e983d632540008b9908c60f8c01681e90e8e2d2c0278cb289b3022c3a34463800209c45cc41eb8002104c5cc400188c6020400081eb192a13f4281840308ca2abc06e84d92159118e0f584011929000600085370a6233dc3008080800317a40f58c9500021004040400183d632542578579107221043a48797047631d4000802b155e2d541fc93111966337c24183e483d707ac2ab846309fe140c8718ccb0bfe109c67b44638aae17a42318aaf0a7a0204257928d18e9155e0f584fd0a062892231c53d005e07ac2038081095e08ec3c7874d0af217a427e850301e611920f5c1eb155e118c2018c9488c72c0c2148ccb086a17aa0f5cb03004e118c67c853b03d6155c665823b0f2a1f7c30983d71929184e013823b0f1a13fc281841b0b321e2c20084af010117ae9838cf68aaf118c67c853b1606023426c8027047610a43c68c950e8e07a4200804c88c7118c26cc5010a0601240258ab488c72c0c0138463199602342148c9522d62d540f483f70e96057c65987572511118e9838cf7086a4ccc64a431389064982185c09721410c2604b81c901f2464a0f6cb0314b633da0f4c103020207a20f5c6130c2207a660f932719bd07962988c75237644da0eecb2f047504e619a82c90c8e1a3c38f86330f661eb442f886706160c2433786b70a5604e43e0836303d21ee42f5855700564a3411d41398c661a3c38f82c9066a1ecc43386b70d721324323885f0cde14ac3d6830b061200ac09081e503ba20b43b1830f0cc21edc189931317ca156c0f5813903da04fc3dc85eb09b2118c4f988610582246a430c353213d118e11f857504722bf4430890106b6118c14091fd1101218657e82310a1e05cc3a0806500fe039c45644d989b2049c9cf857883bb0cd416481dc8f671ecc3de8860a017402c3e05463831e08ac27081d48f0b031c3c254618ca212420cbc4df026d064e0cb8192a8bf027420f545d8296516e1128172a8b31d241ef5457a13251569cd908ca8a7151c2df54518d3a149c20b84c4a89f06643528378a89b0d5c11783d2835f0cf40d7543b8a8e50eaa25d4010c42187410384948327064c00c544984f605e28ccc1992331511e9d28cc48d3b1a743508526a88b2be41f054218a72508237dc00f0df5510e2dc8c9ca8830b0c05f543f89f613d4507543da4ee2a6aa0dd41b283d50ee2d28526a87346fc5a345f98bf21c6aa1bc4fb09ee02442cf8414a86b13ec27b84f909ea290c1f48a1aa8671ceca18c6510cfd50be67293a516bd50b61818c62a8570264a14c0390179509e04c80bca84b) (ReplayFast.packedGroup 6 0x4b222b4c56927d551c613282b6a8df138457e43158f9a1f243db87bd062951b621784351e8548be09b83a08b23164432892f89d97080491745f38b9e17ca55ac37f1d9515c65e08ab480c301842b8544b8a02512a2c5c13f0b1503a62b680e88e3f14f438f41e9844607a29f6c64d27d94e6604b92108eff085c3bf41af843606ba7c2c0d72731379e7c280431bcd41560ec81d720aa046c8b586e8a36f1cdc8db546b85d2392aa34c5cf2771519e10b90f4a8cb1f441de544d8fa22004922544583ea0f4aa19c3f508115056117912a9dab39141728ed4a81f4d1c9fbd3fb073945d60649174a7df087c9d053e7840a0ada9ebc21f27ad4f3616185c2a75b3ff477982f11ee94ea634c86e4a74f165c14046f389ae448218ac6f306294e7e2ef82b68d7f0d5c31f46bd8d7e1bb435e537da79a17ea9afc37906ea16bc5ee47c7831a1f1c1bd862b0dfa0b6c1a38a34a6af072c9a6c09923254d062fb860328014c9e2ad85310af544060169100a627193c2b95101a2020f5a2c0c69f0d46160243cc55f10f14c0e10b8215042622aa260c4c709821a64278528586ae3e6a4dac73b250922b62e788ad13694b7e36c85c6854b173c15252b78e121b92957c73f0e760b12956c73d26bd0a9611f82a4a51b194c195500d872a28d27fdc29706f53fc602580689c4741646fc4cdd8e0e1b921d6ccdd1c4640342178e14830f0eb43938186975b2eb47f88fe3084a3fea861d0c300d949fe10d93a0830f17340c3517da0fa44da3e3c3952375079e40087c7081a079c8be485590aa209a3e0d34d0f8149e611281d103fa05d292fc35903d917ce39785f29fe710a47f94d6583063592584c0b1161149467ca8df108523e1a91fc653247d48be101871aa39b194c19351bb831a0dd223ac4f909ee11d22f5c6530bd5468685183d6a15f1c1c37e86828f7f157c3df509f8d02400e38386e296fb08840724b5596fa2d527cecf1d05de3e827cdc229073644aa7cbc14b09253e4e11893e69f1b07f40fa81d48e831d0491d46eb81b21baa7c5c2b9052d3e262c894329eff16e48574f7d844a489a682cd0523413d562a385c29d9f3c0c7e282fb1d353b367478ef7060e400a765cecb06062d52765cecb1c8e0bb471a4ecb85d60c1476b4e6d88523fba734c6d30d8e1c6a733c44325c1396e276811a9ad7112c9c14d69a126074a6b2c217099e1dfa641cc8319f533e626584d71275150ea03854299ef16842d1871a99bf4e149ab4ccb8c42190a480c7330d0d047608e908c91eb23d419989009967053c3c14ca18c4211f264bc09b013a16ca64ac70f0e021a1a644d3a727523c042958efe986f18dc31c852690c31cfc4304901866224024e7c73924a123d647a833d139d308636e93fc983f16bc1bc42878ada19441fa4005800a0a1a605cacf0d09302672182eb1da52f9677286651dd12f860aa83f494771884a1d484b8db22eda419c6d928a51e6e0a587838ca2125235ac217099e1422331c5a7155117be35a884b0bdd16de32e93408a871e6c7814361896a4e6a021c435008616dc6b083610ebe1e5c9a487831d910d864208043086a16dc6b0801d0a863b249a487950eba0d847c183fb04f628ea1b0c43500863b249a4878d0f4216dc2178f7f0aea102493d84431eaa311414e8361065e0a048ab857122a90d869a4878d0f42311494887950eba41ac29b8043086a16dc6b0801d181230347b182611e4e156c024921317ee0a8414f85790af601b409d8be501c217b43318b2f0f6e0d844194543808610d42a18841008610d413882591f063c9c2958b278ab64aba3c1c01d0f0528ee7be8f63101f0594944478384b209b47938f630eeb012493f45b7886a010c2db4609888a030a2dbc3fd080e3df47c1852b0ab209bc13c8ec91ec64d248dd92ae8ae315c4130909904ad1576891857a8a8709b47b144b9814616c414b4473a80611f20b1d4150fd1050604e84470839042e5639288811f12e43da4043901e11cc21784010806010c7348f931aca45bc8b585511f2a3b3433281e48087100c200880f08e6058c7378d2d0a56023c7358519062639cc8378043281a38d2047c80f0096007423984371cda2cac5938467096a104c2c48e351cb6022c2ce9279281e50343a380e101be023c930814102161e0a0b1c4030802203c1ee842f086e45ac02081631f4235a47ce85330a323e5c089841307b6147c6054163a2d61004407916f0a52147c2a88b290b6e150c7698c210c123e9430884830096009c21793490f1a1e543a4880501121d741f283e108e24a24035855d020a058c06f8a3a8b6f100c4078be10a323b5c6b7940d0625146624185590cca18443ba800707ca1fa43a487e5108e20e428c85b70c692f867678d6703ca19947cd480f88e6203c295840307ee358c733916f22d615447c88ecb0cca31d43c9878f108e1d342bf85b910d1203e20083f71f191dd630885590a66120c3328471100e20143a6885725bd18262018d6a8a8710047cc44ad82be040c012804b090612b428a8c3707c912b60af8103004a012c24184710eea203a239c42f086e104c2398011002e0f6c28e854d095a150c1838f95184e3e822a1ced1184e3b32256c4730022104c5f083db0a860fdc2a681210c122ee2239c4ad183e11cc5f08413024210041fb86091da60c047bb8bb918c3))))) (q (q (q (ReplayFast.packedGroup 6 0x2066c25d05de040409082c70822000427e84ff088202041368487262a1b741338b9315f2033453b801f0092057c964875b0ee213ac09340cd970e104400086dd095e033450c8b810a36148c016852f07ae2c9431e444184da048416384110ba2000212ec2c701961044000825d08822ccc4a6826d0ba34ffc2434441819611042e8863511922dda31ac0cb0822000481484410ba218d442b916690ff0034900485784da4c445c9816f14ee49f45c093c50fae2014530871587f62e1a31acc5f04da2eaa2e8c2f10822000481481cd0196317c16385d1162a4d1c208800120521b7c685927d086a3292220c411000240a406589d90882231c62f4441809a10440009029058e11044ee85d1882200040e683c7073a03e42e8444188220004814808113b21c54257931117262eac30c866515da1aa436f8635174a215c579878a84bb097459b8411000213f427f804d181e2b9a12ec0cb04f630d20adc87f06622202065caaf04e22abc04089d907c60bfc220826702b6104c6528c7d0fc21d7c12e832f17fa032c5604441955e0f8c17f80810882104c652826f16da2b02220caaf07c60b9417b844096db4a7c42e4441847e0cbc208800109fa13fc5b68441180d2db62a7871104120cac31182db002208f259ecb930906298a557caaf195210440008c8d17560be45bd81cd167a044419787030e222db265ec033010a26fa646caaf19522cf4088841100020cbc381871105fa0bd464081cd16db1a0c5a7c20909fa14040fd8c8c967b2d3c5b68c30965b4f0c1358178955f0cbc3888209165a0cac557826504cd2cb655782670a821044000832f167a2e3436e8cc716360b8c65e8b2c998f2abc1338b3d082200041978b8d0dba150417d82e516e232f62cb876e955f0cbc2088001155e2e3465486dd197a0bec171894d165a150498d4cbd865e2abc5c68411000232a436e8b1b05ca2dc431187030e2218fc8d28686995332a45d582ff163532a617d82fd16c930b63d09290955f0cbc3888209047e0cac59e87030d062abc6164c9f806604d2557c32f041213f428081fb155e26ea646c9bb026a00cc0bc4c2d865e1c44104823f06562cf45a78411000204840268c2d05fa2c549b58c30985b0484026841100022b349b58b70967b0cbc208800120be40a459e8b7105c22dea065c01f00da11a40654bfd98be2d940ae8ac0971b2e345fe8b3305ea2cda5fec2fb060230d25c6cb7716360bdc5bd45658a02140c2b24b6d85fa2dc25a7c2e705c62eaa2b2c56507e92be62418af715f249624e6c33313992c3e0368c2d024d2bb64a6804d15d92bde24190b28e8f13fc280848721d61d1c5a74aed95da2b32579c59b0b3a2e3499f8b6c95db07249a34adb82be2a42551c92913aa133c4eb4a8b82be05845454a5b82be44a252ac049259128be49e893909362502512ca3d21ca28ba4eecb1505e22b6a465c9a1099a2662464d1bf0a8a2762065c0490195231e1788b768e8f33ac1838b92890f121c5b28b1b05e22cb2243c48718620bbc5d544618a4a147c2e1441188c2289420888ca88c31094215842d0822327c52d8aec8823100451288c9085a231c52a88c7144a2324216841107ee296c5794411918e2894464842d0822100c52d8a6a8823231c51288c9085a02042308aa313ba007c02584fd0a06119406e806b0eaa1d2496384110e8e296c98b4aa3918e2a8c9a7894c9547048403282090e0613f428081fb0e2219fc0b989ba918f231c512d3072665232646488cba722323466b843314b62bda464c8c70992082427e81fb040613fc2018aa314b62bdc02681a10242057c0b981d31196132c46448c788c213f42818a25161d118627f85030bd2118420d88c70c1602043038cd7272214ac1fb840319522a8c0258081095e15e441c883f0e921d7418992c917fa331a55dc0490096032a463c6070856109464f83f7197a100c55d860b0bd2020446384131749231e2578531118e15e430788390e920c4c89a8ce6918f14c42bc88c7107111863038460a58300349604b2380962c8a38ac52d0a622eaa230c7150e164ccc2d98b0f08c24e4466b8425193d4e46218842b1919118601e846119c52c3e9c88b0f085a335a9c8c43708562bda999c4ff0a06438c9999391193e10dc5765391886210cc587460589aa218a2abc73f288a155a2fcc6050bf1281650283072721524626a87d4a113070c8444b238906057c08184a510221d244028b22a91f45f49305473a8e6053c249548d8fba1f64423874d10d1522e0cc86a525fa0de425c90b5233152262e78f7ea90f135489054859b8a37fc1788de2a9070c1c730524d8b724932a40c6510d0551fe63a80210f1a1e543c7906b0eba49963a691a7061e4992424c3c70589200e33d91e68ed70884063872d10061fec3b5882510920394284843724992c2626b8b08a4cb15ec932806c827b04ec09e857ea8fb127c944547b93a205ca8d2c5410c852f1602f8bc4a19f02c486746b78e4218cc19f86b7234a49b2a3ccfef08563fe28d5c199235544f6112913d03a1402e805920aa8ef3be41798ec6a8eb035c00c40b7844a07f40e880b5816a02dc4e8547389222f9c32a82daa79b026401e80bd0a9216949e653eb8d321b8a0f3c4d10b9a079a7bfc4d51efd42ae02092568aff42ac3df457d8afe14442be52c9803e) (ReplayFast.packedGroup 6 0x6349bc4bab860e382a5d2c0490ab64ac25c9c2ff1df12e3638580bc970f164c39d91110bd62e06257825696f7476c1074b77822200625b8c0f501d6083a5b6c54d19952da6441812511152d965b28dd50a56374a5b2c5310a6e38b25a7c227031a074a59ec9d121392cde169829100312cce0c984c2965b08040fc81d2964b029400c4b1b8b92124a58ad41909452be640a84a295e7028404e857695db157c16d4abb8d3a13120b5c1950322006205dc6830c9a0b6a028c03902ce05ac3858abb017606c40284ae781421082570c53f176d2b6e1db8149041d2b361138500958f2d54a3b8e3895830d944374abb8e1600e48d180ba955f1cdc26f850e9523035415b4a8b854e12e202ec44322a9016602e8059041d11a67478d891fd611a43af87e105f63bdc54584131fc52a2e6c4852f278d2a1601d907294ef14b48344a718a724592535c0170265298e2c581b1041d298624a910f029e04ca52ecc7f05e2300a50cc09f041d27763298f0a93b308a40c6839503a1274e1ac8176937f107c20e85ad098526be10791db10b526362a392cb1606187430f85f90b812536328868692330ff424b48db91b605940af8e3691b7350c0b08d26800300045e24569800215a22fcc0010bf123260009340918f00049be48678002492a42dc00120ed215e0008cde900700046b447ad800233da239c00108e51dc60008f7c8edb0004734475b80021eb23a3c00110cd1c6e00089ae83d700040f54479800211e238ac00117611c4600093e48e1700049c247038002500a31ac0012801184600090468bf7000496e458b80022fba2bbc0012125158e00085628acb00042fd455f80024712281c00124411406000922689ff000485f41178002045a27ec00123e513ce00091c680a3000402844eb8002216a257c0012265129e00090f2890f00048454471800242e2235c001210d1106000907a8823000438d420f8002083a1f1c225178e05d2133c4e5227d09761a98f9a84131b7c2e242038e7a50c20fdc55f0f15049e0e58130819b1e3c3a692aa8197161c293404d8a461902000c00109fa140402685971375013600080cb0e0613f428087110cfe26ea000c04d0822000410481fb019a33fc0b94105958e2bda040c021010248d2066c27907c5032e093804c810343a4123404d87c609e4065844107c60334208800101022a4453b8a850602188c538811124de29ac401804c8103097404080cb08820334208800104ce2dc4101862302424b34082852b1749099e12e80810196099c257853108d626342bd446b8a622aec25783e309fa140446d835328fd04160408abb095e082427e850103f625340b992c911b61572065c44101962eac6408105182a10046524105860203346188b6502221044000804d24de2c52065c0cb020a097613d83e2848f00846744105819a301c2208b7b060e2cdc0888411000201349378ae68197121c308844107c60334208800106060c145b88b1b022213ac5c08539019602040268acd03964d840b7866514ee091c9e28ba50fba1abc99740cb88820c0c2758b81060a2c6c1f181050fae1d24065825c820b14e40668b7107c6104400093c514ee00cc0b789bf03962b3401483d681971104181848708d6032c1ff810488d700342b2810595ee2e1a065c303088229dc243830309d62e040118305163603345b8811114ba184423583e30196104400084fd0a0213cc9378133159a05649e287d70fc21f743a488050ebe205427f8a6316d22cf402584a7062e274c23883e1145202240348647020a162c06482210ed913fe57b871489d70c0c1828b1b0822000448c8acd24fa0132243c44108d62e4c675830318e511ae233931526221d1a220c26d07c7032c2208c5f08d630d4181830507c511ae065844118be11ac5bb83071666104400087110e0603346008683039a04445a7446b84e2032c27f8503090e11ac5bb910515c213ac62c93051886104c2148c3a89d7032c21a8413187511ae27580cb0882317c27f8411000213f423544eb8196110462f80cd1802104400084eb16ee0c1c599804d022249bc57044eb819613ac61d841100021b7c62c8487220a15da275c0cb090e110462f84eb060e104c5bb44eba2de2cca243c4410196317c0668c010822000427586df090e2ddc2a9830707b22ccc2e8c1111821121e20880010dbe316428e8551090e30ea276c0170531121e27f85030836121a275c0cb08220004275854b0aa2316461d84ed039e15de21a8ae089db13fc208800109fa13b2275c0cb0882317c208800109fa13fc5bb846b860e4c3c59944418196033460084110002082438884ff0a06188c2208267047e0cac82f82db002e11ac5c686dd263614742a68547084630ec62c8487884e310a235c0cb019a3004311871104121104133823f06560b6c00891188883032c0668c0108822ccc10481fb02ea150431184110002190c36e8b8d04ee2a2c46c444181960334600820909fa14040fd871120be2cb419540cd8196033417582e908820f8e5bb827107c5110613d820284bb09a45b442038822000427e84ff07c625340268c0f1599033616380cb0e1608240fd820304ba048417980cd186a15dc1bc8c8104e62a4400f82750102099c257804915b605cc036875520d6484c16488f8819b097406680cb05e6317c093c41108d6)) (q (ReplayFast.packedGroup 6 0x24f24fbc9ef13ee127c46c54e392fe218c4cd436d86da0e7aa70c31906ce083aa6fc2f11bcd5376563830305d23e1a563cf0305da3b2255acab5158d536ea4f8ef4a2671b343609132a9b3444c15b548d83fa5232a44c21d2911535e38987050cfd53560e181b7041d534e16e86930e29534600c8cf3822a33caa67d4a30b8953362208132a9533f641788f68a0b31cf439b863e8d031c4c38286809c474bc468282fb1b7937de82c8e23295210946fb4ea59cfe3b941778f689b7b36f4752842f086a3a4a2e0c5470f5a1b042e051bd8a6246f411d54cb8b52106a613c52508352e6661385251731532682e862326f3046408a937905b1531e2d4842090eb21d491954c597b20e82a61c7330d014e1e5da84b5002e2c0c21145ad8d2618d22d4c5a90b5943469c390d08f131e2499354c18d8a529aa5fc639094d52f62d785ab1e1552ee36c8cd2a973171439994a30cfd52de56e94b5886a3152a54d0591be93cb601794a89bb337640218f2ca9673d14a368ddea9631cf433f54af8e661b92899c3b7226552b698c89baa1a3434420846a1a70e107c20e86a11e1552ae27181d8a6fb00a49be54a9804e00ac6d854a78e0e1bf433f414f892e12440a78bb490f3167443c54a59256250c1c2892c979324f449c849d1189273631d8bc91399528e2a386cd29431eb42e1495f8a4a257aa4fd49f06020ba4737549f9eee0bbc7464f579d9238ec1758eea9df73d5c1778e5e9b9b373477d8efd085a372277dc425085237426e6cdcd1df610cc786548d83ea0742388c2250e211e7e2b6879ea53f081c94f54718bca51c29f9c58327e54626315948c8aaf05348c4434b8696155a91ac02f246915c6984857081d3017c074549d896a147421080170a3e11f29f4c07d00ee0062257c23f095d2cbe1d78b2e8a3314b428c47c7872a1f1a915c22527d1136e91584db1279526e18083031d05526672882ef1e4d3b4618182ed1da11f6e32d832a8b771f6c2dd49cd8caa1242479c9cd067a0cc44794fcb884e3f2a9f2d3e5041d33ce08c820e95ff2bfc218843316152bfe679843515fd296600b819514b14cae6b984351af94c1e2178fca89b7136c51e482d8e4a4cac4164fe79fce36122e4c5c9092936662ea93069a37366468d84271a45366621a84291b313f9e7fc8ef303ca3f9a42ac72310aa1422a4bc651120152569a588e3067a261aa49c8df13560d0c4c149fd93fa10429b1d229134d234e46988d4924f249c9b18988a91f1cd4373548d86d20b62a3bc0a108394bd697a899aa8e713544c44acd874e2b341cf54458c6a479aa0cc7090dcd500e26a88e491a723941c288d2924f0e3c1c68926932f267c4cb899aa7ef4fdc1d35401a48245148ca44af806e12ba4cbc49b132d06ee87081ba83230dec0c88aed06ed4ffe1db81510032083c08c832ca70b151c9c253e583262b9a9c9c01725c14e4616d8c52a70b18d431d537d805a369a1d1c0a523b606541d15379876a083a9a3c0390b154d0602f814b07e94cfe29083f4a2c7146c8b1431f863e055a828c1cf2189396e3da8e5a9c07380c2179050a6773ed46f984351f514cce03191daa65f1cd437153178ca2055a98ac16102ca34aa83dc6fb0ea50ca632d83289c1f383c83d531186ca0b642928aa8a61f196c19653078b66149a96fc09f0531271629f85c291d323a44e089c4a5bb43c41074e218a7214f47108f22a59718d432050b986fa1a7c85c45458a8a46fa958c365216a26fc2d94a938d3e1a8c3dc411d823a4262238c3b5082211c454952ab8f5a1702910c5af24414a7e08a8aeca32b1a948ca48c98a8e23243215029838640a2925c73f1299489e00083f4a4430db414a52138e0611ea900c51b0c21277639f89dca3e7005c06d51c78c6a190428d865ea38b1b2c34c87b5023545962578610a27326fc08d5135a2720b6a843c6cb210d44ce32d8410a20b3ba476282f31c6d06ee0dd811a9efb3b9c7be8e80a2031ccc2fd4a09a16a51ca4e6c9cd11fd24164828a08a1e7168c549c69f0a4d27f654986590a4d2416482849d13f943ae46c89ef093a27ca5a4cb4900d943a601d8ce2a1cb22dc26688bca1ab087444050bf8a5a199ca4750b98d46149a84ec131045e162a707ce0f02c23432849cdfd1bee10ac6fc508b822e11ea843c6d7082141ee7078d12a0ef19946fd4ea5a7263a926decdb11b7a109c6da5069844a074a823c39d074e1b5457693fa8cb7196c32b852686d70ee4145836b13a2083a814d2bb017a055c38545ad8b5a10427f5d06f0d093df61778f6a9e1719cc33c8410900708944014e69802e444a6b4c65f0821342e2d38526981f140c0df81b3181d33fe1b5839c99ef4cec46c4ceb8d921b542084c7f82ca31fa674c09b01b5335e66b866d0cd24002673c22503a1337e86a85c688d311a47da4cd79f6e19947d94ccb8dca1c1c2b990d6998f1eb43b685c69953447c16e8324994b025c9af8292991b02849704c819816497a63fc1611a6128b65168d7098e708fc01b855f06461eb4293446988d23ffa62fc4c109d1316639986e2988707fc0fb81d498771c1c37e8680986b07140dc820e9863057c9e391010fc2001c3af92c8982300f46714c0f82ae083a603c54725bd300e7db83071ce93006366863497fb114c2324bef8a92170a5e2c665291a4f125d8c2570c22) (q (ReplayFast.packedGroup 6 0x1c9c2f8449b893612844734e6d9fe619947038e6d1fc147ce435858b23e604d27f9cff31fc94aae28592aaab07008c0168d26ab0316b4320557f93be0e1c49649039206469aabec34f04ad28ce0ff81f703a122de50688b713e24f5c519556d88961022a79c1fd06ce0cb2765ca6b02660544088832c958f2b1c204437386320c6c1b98ecb041d191e1d983b512e1061e3238186a8eb3bd43328ef89ee71154a794a2b9456413cab484291fe60bc47b94f1d9a82114a769d56d082135060699474958f1eb49dd841085db2b1c78e82ed1da62f146a052b78e024ada66ec6ff19b955ee41b8172a76321ec4295393a7624c1223bc47708f64e4c25f502995a640a29bcd379092955e652e8b78aaef05a41074ff39fe6382aabac1c1036a083aab9c5b7275a4232ab8c27b081155be18083031d3529ae0078a6aaadb12bc2f3556b93e226dc4ef87fd13d52c961f6844b08862c9278ecf1d1bad55a67758f6f05e23f92ab3d2070c8a18ac9124373841e0dcca74493f927e24b444593d7126555960a8832caac7067c71355618e3e14ec2989016889b0b5c43382d919e61134349555f8e0644ba847d08f17b14ece67c93b2aa7b0894a9e555d82961254aa7c6ff2a9d4a2e84689ba8c534bf49cd837706ea18a49455559aa061192aa6d54d0811553e383870f13f94f8e9f181d6aa9b0fac23255498c8a0b6c0a28172a75b4eb49cd553d83b2447434653ada5fa21ba768ced1275953fe6a782ed1a811e161d88784a7d7390c1828f20a7cb36bc2148e88927324e44a0507fa0fe1efa78ec4291e253b467688f1d05d23e829bcc7070e1e1c4c4fe4ae78b4a2b9a995d37905b543fe2d2844727c937ee2b48526985b3bcc71c81a11b8d302e99c8aed156925ce214843520550e164ca897d070a25ca4b6c1bd1719215e0e281b910ad0cd619a8333068225b25b7d0ff1b2210dc68b471b85c20bd45b744ed8b5e0dc4276871a898f1a74263438b871654f46168dfb181605da6fdc281185b164c1c5c38b2a7a55640958dfb26564fac0d9838b0c1630b4a9e53eb844a416c0bc532baab2182c1c5953d025606c4616c281185a08f2892c60b17820a026fdc38b0c1654f41409559036a46fc616c51b044a436ca888409000253fa1c5c6072a7a0b041c5860b050255346fd860b050254f41608c2d02ee0e7484b8557182537ee305828105820e2ca9e954d0c160a041c587352a7a117427493eb159e05da616c38b2882182ca9e81590bd20b041408dfb08ae181c9cb92f12a9e4cac39a86a90bd205dc56795492a8a19945e2839d0afa3f0c7ac835d185a20e26fdcdfb1bea344c6ed852f004601242ad9124aa9b05dc567954c8717181c1c54e5b913e02c4492438b88ba0b0415e83a70c160a04a20953d058605dc3b98acf08ae13c408d84b91cb60e2caae8cd7124226aca4389b0aabb38042788e04aab719a43368e2eaa9b5534374555982ee54f2aabd2a9098d4cce99981d69acb1cc46b24f7b9ef60bfc1738e629ef73a441728f7a8673260c4d5833912d5540686b86e29433026c50c44f389e65402aaac70b2325554e0089212a7cf4f9c946553d88ba54f2999d04d2665554600a80db19e549ae10081f924d540a6223820e97ff2dcc1748bfe9b1f02fc05e80132051238e471887c94f3513c273481b90e2206c07348e394f22252468c4351b1d0cd6468833511c554e61818fc49fab02741074dfdaa7237f421984351fa937f66fe84311bf1553e978845721095536852954b8d360e72aa4d32f27d61ed2490c92101622252aa3d22525fa1ed2a9dd11f25fa51da72dd2fd1cb60dea91bce051c023f8c21b8fde9f9f00fc98f4e6185da0c147304b7d96fa48dc40d4fcb9f9e54ec2188fca9f9f3f0c7ea84251f9d55167ed8fc52a8710d46ff5541804600bc6a1553f8076509aa9ec5950502102422b953d27ea1a14143800d223154f64dd859125e544968928578aa773efc2158fbaaa733f0c7df84371be954de6bf83071a5d3b2676482e71e0554d6a9a82fd05ce3502a9acd6f05c6353aa99cf631db60bc47e245bb8a6a16ec1eb47918f2208eaa98c0db088154be36c85c4aa5b117ca955527aa4e43f2a95c45d017e54a697f85c4aa4f2bf4a92c607041124e624f8938aa472bf4a90c0f92101547e67982daaa372554a8d551d8082162aa8dd4fd081154668e38410aa2f4d04204551580824e8aa89c6dd09e154460fc820702f11aee0fb86baaa1f0fc4031550d8a3645baa85d16f02ed542614782b6a237179437580d92235541e0e480beaa0b4b9c9b282b68f334b443cc8a76aa07179406c82b6aa0346e429354ff8812115c1fa54fd882215a432f465b8cb60c9a034c02300d153ee07c8c10a9f3008c0168d2ea9ef16ac2d78486a0f74d8437d810f021a2dc48c940f5839200e483d812f01d603d422054f581f2338a57cc7dd0cca2be23f7d2330fde10fa83bd0771bfd53ce8aa8408a9e30fa423254ef8a8e1184320537f85564dfaa76c651278519de33b8671094e18d48d244cd899a4482a75c11906f5300e6018ed8a9d333cc16e54e794ae02fca62c73f1469529616d90b51965295e119873f07a51ca69d083c50e52295a939c2ef1edd22d692094c4871722d4a52838b13f115fe241857e916b49cca524883916a220c24f88baa9cb445415b53b3a766) (ReplayFast.packedGroup 6 0xe453146b7871e1ada6b4c3b32139257e4af81df0e8a35a2734c2fd1f5138769bf84ec938726ec9df9127138617345084ccba09a53340ec4a3f947e2392508c907141e12845084ca9ab4e300a5c9d0f324492c5e2e689bc95cf1ce466541a591d206940d18dac958f476c0eb4a5d849e0ada51fc9b1094226b2492c2612a060b1248bd37f082123ae16d94eb05b123a673a8fb1034237ca442c925071a260a194c10d0651217e4a885a68edb02c444c448f891e083a363c99d131625fc2e693b089e713cc44c42dfa57602fc8e982de89db13b420844f3931625fc4ce93b527ad126e16282612ab10ad6ac682c4832b1714363819504cf0d4ca0a41958d8e02140ca930904ce02fc2e286a908c2126c1a6864509e6115415a934f260a09ec176ca2b24a20bb2279c6c704ce065424d834d010a0b1413d8261269e0ee423081950c8a05a40b6930904ce4a4c2e2840908ca0fa42f2956d2a06197c107876d013e3b4488991ab2765126e98484610b8a412434681110c8a32f4279853f25ce126c88f86ff03fa387416246c7832a099c09845a7a21610249219226832b0654042817704da0654042817706a60cbc4a8904304ce11842e28ab52a92046416c823125ce1a6c2a4853f047a1b4c8228451a766538a11ec40908ca11241f494fc82330b6c16c8119223d06562e28195252611842d3854b047a104c8f592e700221144136854b21ae1ce41d990fd04e20ae456345a7832a11842e28ab518060d1c16d82d9002e046488f85a71f1511461a3912b03e607d412c8ca8832b06542a585c3047a004497384610d8e09b42a5823d00224b9c23085c504b20b14228950523660b72363c8ef06b60b6c98e908320c511461258325040a54120cac451032913ce14084c184960b1224dd2e726ca4a4c23082dd18e613cc0ff8ff288a315241ed80110b864b9c13384610b8a16d455a8c0317264eb416d82dd2096245c97e911f0e6e4ecc0ff9505211a126a15ac73709be4ea2158c2610b6d065613385c5156a300c825835b08a21cdc260850f04ce2ad4601904b06b6114426085c50e6e245c4e2831b06320edc23085b50eda137c2e582b50d8e0ac455a8c0306b60c6c8258b93017e447c16981ff032a4fa402288eb00320fc44fb88e9276239b451f44c198062ad42e28737209611840fb850d256e1b9434d82dd002e444c9ec445198062ad418c84610b8a08dc22884c10b4e217c73482dc90bf0edc42f44c1956a11842e293ad09820b748318119214e562a260c5c5256e447c0ff93d888a30c6c18c83b709d21b4c3b68917056a4eb497e82dd29d2005c08c84c108a2107a42fc69b06de485410742b5876e0ad497b94e8856b0ad48ae42b1a9d20ac416246c795ce3f5442f426788c217143638bc1110a00e467191d329e2099c8fa825d0d1a00e405e8093037a029c748816920c6298c52e8b16a9e31b1c44294d980724aec09948858d8e4aec5e0846129b222129edc34d27b5536655a8c03069a0b6a442c6c717822ad436392bb178211842e282db05ba474c90d92e719c62d8415485490a7e01f414083190a0208ac20494f113751b1e3638885025204ac11284610b8a097416280d527a2326caa6905b256e075c388818b049a5362aa6c6c7110a04ac09480d507724c242e2826708c255d40b48e90a7a31a3432281490ee1221651986c7291a1dc4673818b222608942e2826704ba4f44aac82c48d8f1714ad282291f360d1c15c888504f609e497f86c69f0b28ac9288dcc8d8f171411486c7209a4adc0eb8ae708ca114c1f489ba8d8f17142308f850e720ecc9a786c7158f2b1c204954d29e2197aad2c5c525fe56941ad84652b534efc4dd55a5858a3e1498484610b8a569482d8cdd1c3a569e3229048ab4b3e142e284e314d6217c4dd846507d21baaad1c24b24313e165198f850a96171413682591f363fcea8282c49f0b17140ec84e5295628ccad18c0306b608a40e8826104f22b9c7c2854926ca2ff27c2d48d008a3fcc7c28464ab47300c1a383b70b8a076416282612b460aac3b6831b1569568e0ec84e52ab156863338a769d2308948248c030d1a0444322812b031a2b6c6a084649807300c5c9ce912b422e4c71c55a185f20bdc7234c039806526ea4d8ee9060a38da528c07b00ea00624a5c94b09a62942acfc3fb08a54d5611093549293135c2658948ab3b43cc1bd4e9185f60bd417e8e90ab370994accd15704ad3dee7bd931cab2f102422a83f4aa2f545c0bc550b8806542aacac03f0b1523a64fb838d11d1564e2008280ab2333cc16b406384c2018aac7c6f5231d56368739155056d562e7458ef3060e3ff2503c5a3076a420c0c88917876e0c6c3d6449b9366245c24d85cf2762281aac4cd0f1a1a0c1c6924f9d9f3a3ac2ac3d18927024592ac2c6650a5a44daab0c23102e543961fb8be69e3b0fdc78e84649e07239c826806294c3439445c46558caa29825fec3f717f92c6e0898b1a8e3f558438f8f030a5a3bfaa08c66514ed4ffe74283071fc94f8e1da82d6a4a30c0c1749250a71b3a5c1778f82a14f04dc9d941eb83d607424e1d12727c64dd21e4c3c90e8927060258865282224e628890a70ea923ae9c693fe91d324e4462449b91d2270424d88ea938323a44e089c280b7016c06d53e383d2214a7f9c2290481239e9f1922a8be3)))) (q (q (ReplayFast.packedGroup 6 0x10241f88f852402046a05ac45908be0d3409b822d02b20b0c06e924302e6461c0a280b7016a104c1fb80f9057648ac881820907924a8c9098756816b04dc1168173016e051c921845908be0d4c161840910be255407480b524560f248438569073e1a94273495184f605da176d15d183e1d1a09bc0fb026e0bb4116820728910bb607d845908be08b409b820702f2254495a80370e2e1c1438982c301ba0d644358bf904da191c204929b05da01341fa910f2896044c32081350a3a151c007841f1a35191e1fb8451a406265a176c3b3076a0e744a88bf910d61c343828713081211442e292930d521b941fa84e9221e12d417644518e1a1c14371864718f62b8a09bc0fb01f211440bb90b124fa04da36bccf105ea4bc225dc69b0e6e1b8a09bd0b108a2117c22c858f0b2e1b5c1168179028a436c954814902ee417c13882bf05761dcc161863f2b0212ec36881368daf09c411682bb02f205243b981770d76162c00786d720925644322862b0a4a3fea36bc6bb045a05dc2c5800f04e20afc15d81790292436c3b982c327b2257c8d290b525461b5c89c51a5a7ee12e49d84ff1845a104c7f883daa16311441168179029205dc35d951d2b2a0a0415d8fdfa50e1022768c6851202190a646d1a50d86121a228c0f908be01fc116845101de54749218359132d114613d84508977479c36785ac88a31144077826d06b20d4c858807f065e08b41618459081212eca3d929308c24d04aa4820f191a3e142d3c4c929c512ee03f845908a20aec077826d06b242c411684bb0b4e05a42c5820f001e53c4a45920f0236107c28e85250c821ba497a8ed08b4f169c291804d2a922ad225dc26d1912114415d80ef04c242c403f822d01ba13a4278948b0d3256447ef8169041e12eca59cd1b19e2341490fc2e91bb13f7e7ef86cf156911461a990b1065e0b0c1ce94b304120b0c2308459243e45ec22854b3a9660d4c1ce82bb01de08b422c94dd02d2083c0cc94f1a8ee046aa6ec45906a60e74858807f045a442c2d385232a92537425c811aa9670d4c1ce83a70d3603bc1ac807f045a0b0c1e484e90332083c0b48fdf845a116420485690b4d3efe60a8d049f03346ca594069809201a268dcd0517ee302e68d8c0a87931b5c1e44e219f7e3f7c1708f80800b16740024a05940a3e9c79182ef1d6d05ee710817aa9d7149434654dda7ee0dd2a6dcd8b1ae20b9c6af40a18142107a769c6d50d9233ac1578ed2a427422c3499212809b146c02654b18d3212faa3fc461265551ee16194ee813f027c1b792ef29d14f962a6921698f7002c21a8c7aa54733cc9f251f78e0a47da939d4ff05d20c0c6b74d8da4e63baa034c06900464a8a6accd59220e363209bc1372766425c7b3547182ee09c48df851b2a2d4f96a8f869315d94f6615f83a6a7634bc41d682fd1a093026a4f8c0929b54cfe25d947692e725cc2179008a5db004c99f4e0399e20eb41818d0499e3380c678522fa45e384471684311c4d48be9179015086640d2917c437086a4042900ccd308c24f628e4c20103fe47222e0c7070dfa17028e4ccf320b93fc690082809c4b49049174757a07a460c5dc8bbf1fe220348e4875709061e3c71252b18a5a4bb286ad0331e3e14cc79050338a6214b42958f2292bf4ec44af4e25a06638949a48f169a77368c69d83071a953fc68c18ff1177d3e7ea8f915d11d5257e9b3929912bd3abe78d8eaf05de3e7a47fc1e921a922ae0f488ff043222aa873c2a906d523fe0f490d511fd1e1610c87849f3b3acc21a8dba9d43395c21a8da89b2310c42138ea0981736446c6842f1a2d28265f38a08971b02fc0e28b8c847b09e4303827b24b608f42a3898d0d9a1b0460586730c6e37ec2044c0b847a139630394ee847b139402a823d0e660d641aa86070b6a0cbc605845524761b1a605c4e50c0e08f41aa82c500aa1ccc1ac834f0d5209b413d871f24b609842049339294e29f49f68569295e194487382b724f612fc23283ed1816066c1cc8c0f0cc60b642a19183177230c45e28dbf08663e72605c131264a4ecc2a1918317722f147ce44e580aa1b7c303823d06aa1ccc1ac834f24b609b413d92b108aa1394a58840902620a1c00a8c0aa56313244e1c32f29c508f602a860724b609ec91389c3069a44fc0ca84610daa1b2411e49c38c0e4ac402a9227065e065436a89c308aa48ec2da86c69387181c958835b0b6a0cbc4e153e3a9ba55a29ecd2930cbe528a9d8d29308c24d9432f8ceaa753500c46f4a0389aa280a86ac22121a94dee2a5937a95db4f8c576496d817e00e44b64dfb8f5a37ea98ec45d0b8917962f28464a5ef06cc09652b1878e065209cc965133e268409c8974a4a3024c06d52278dbe065290fc5a5210a106c97086a514b121ee43d88c2a3d73f141788f6297db2fb4acc4a1789ea13e427d8a16a38f01d4a3d4f679f623b8c1748f66a38b12bc12b49ff89a227fa501c4cb14051fde3fb886ca3833bcc7ba82e31f6146ce298947ea3574f9474251278b2e1a12879c6fb2a6204ba853c2f52a71427690f8c0297ff4214aa3471b8e362ffa841d0852a75412e1ca91c0a08b1cf44a64ff381a254224e7c397139d3f5606c94709f17132408d436786ce4ac21d1c01307453a4637f91c697630ed45d8477b84261dea0ddc1b7037539b636491c494c7) (ReplayFast.packedGroup 6 0x111487f908b091a33aa832c085217a566c14040c381f614fc2a380c3057e01a4832805e8187030c303820900d23fc42a585470262300a061c2bf018541961db94d706b5030e03480f920ca03ec2a3805f00d23fc4098854b0a8e030c1ce8c028187152c29f80fb050203e415d854900d24194303851b20f6171422c91572286566406190830cba33aa83dc54b0a7e03ec14082bb0a8e1a1403485490a3645ec22f84092b3226eca2a8060a0cb15242a3853f076e002ca6b88ef06b62c427f8c6070b8a3fc4034853f0a8e4bfc5154ff18a9208f47f850338d0a4bca7f8c6071fe23e6c2e24ff18a8e14fc34286070a92152c28f805525fe11940ca86c90daa3fc4140840924b60b1412683e91ff7092ca8d4ff180aa151c29f86850c0e4bfc0ca839908ca0ff41318fbfa2360b127c2c49313753e060b3871086e70dcc9954f558db24e12781d0b52482483a702cfad1f6210947d44d6d8dd248449f84d1b959e0a042a085850ced332e8d189ba98f708fc01b94be989317ec98b485390a61f443b488012152039260fc5a51ea9303e0348bf9839641ea5dad2ff02612eae034845f13752e0616b82d9002e4bba48bd211122d25de796937c92c725dc2f9494f92c649144a74b4f876e002c47794b696232b742198c4895df1c04a0c497b82ee08c4a8a4771822e2ed23a3c4e1247513be208831b10cd0e861d084ef0e3f466484291948cfb01cc3b9467580422bba316c9d105320a5c06a877087e709641c543bf8c0e496a1bbc3f3092d080e97f931c8353084c05881a880bf0efc53c805f0586080c1bb897b069e03bc16185c50e66089c034862d036a1e1ca18875a8c5b0b0c2e294a7295d0dde1618a7900be080c2e286d528620efc53c8069069e2d3c4bd42038b1a19d433e94a080bf09ec02f40eb877e25ec034822701d61104358405f94f218b402f94a718b1017e1df8a79057e0d3c4bd80f9044e0aec3168b11040601a406e8747294e098413680ef0e3e55d4220840900be122c5c0837709723efc7c04b81970212e496c4b81aace413c9f18435182a3bda1bbd56706ee25c23a3c3bf14f20afc1a7897b01f2089c15d862d16221d1c88e956704da25c470293e28407080c0348787044e48f40da80ef0eb52c4631680f912f629e41df806921560104a538c5908be2c448b792d914d6116428e841e9623089c82d826107ee4cca316c97b14f20efc0e68aff12f629e41df81cd294e0afc1cf8b11036603e415d834f00d203bc281811b09724e441be85250c5a423c5358420969f1e1c0778c0e962325ec1df81cd057629e415f80690082529c9f883db263e04cc28e8c5322ba140a4bdc3bf00d204c22d7c297052616bc4bd431d88220c745c04747a0b644743a34b0b9b5e2eac6e343bf84f60efa515cb1125e526f69ff8eea8f6f146c28f91348c974a64923959c89b7352c0af8e4280bf017c0ab43bf88be0efc32584db069e0c5c07780fd013e55cc4cb44db8c96136c16180ef01fa51fa325c3bf04da2ad21dfc0fd01de098415d84db0586117c03485c50daa0efc1a78459145615762db89ba877f136c16185c52526118407e80ef057e0aec22f826d065e01a406e835b265611649db8ceb0ca20efc38f8625008e460c9508542877f116416184610b8a0dfc2da80690a924b9c2ae8399122243ac39783bf27aa463c3e685cf0f6e192a2aed32b06fe01a416189b3073a46549d9891121d6218c9ea93b90b9e26f226dc45f1616157407e80f9057e09b4197806912960fdca53804518b24b6c66584db29c52c2e07c82bf065e117c53c806916162c46a768a7c96170e9c1cf85a7169d2bfe8a48a7c813f0c6404f820e95c743944dd455d8aba0d3c53cc45f129528ae18c8cf329a60b5496e455d84da03e407e82bb01de0afc515806906b6198481e80dd0aba28249e14a2b80d20d6c330903d0586037422d873d254615765df918317721564025806b206615724afc40b2899252e03492f2929312844d448e78ca229f242fc94912951c26605815f1b79191e025930c8c4b1164a19422d8ab6092209bcd11008635b205ac4890ada189432f407fa0ca15ea034c70910be191c567806900fe04dc09480b5006e08fc3868705045a0b0c14083590c7e239c93794ef0dcd239e31f92ff04021c4c0eb84e3249e443c4cb46478e1203e405a885f00fe00dc11f88e705020d64034822d026e08040eb83b5076e481c38983b30586117c323845912be1714271930520c628aa4afc70d0e0a1b8c4af8b0b160a2c44332861292bf0ed41d9906318f5239e05a807f04da5442034c0b510be04dc0e48069252e07348b58aff001501a605a8207026e217c10583b3159a073438687050dc201fca88827b26460ed41db9207006e056406e934f00164a6c034928e90bf02d4103822d00fe05ca3abc1b32aed02d605a870984f6165c22f822d00fe436c4cb40b580fe02d21f8cc9b14f10f2638087090dc502d605a822d08b20f241f8868522d6545c204851b0a4615b476843f186b202d21e4c9d3016905161b29590816f0eb467883051b7902d611680b521b604dc22c82bb016e04ac0a2828122aa415c20487731fe1051622c822d082651c205bc1ed016b0d3409b822d08b202d40b480f901de098413695750ee2083cac881b321c202dc1fb8f02816f08b409b88e70586)) (q (ReplayFast.packedGroup 6 0xedc82f8c3314b233a403483590f3a49bc31f91f723ea08f2674d2b305865362619c3b720be00dc11f8281010a495438dc3b707662964477871b18652ebe3ce926e94b32ebc10083b303924fda528c50f1375288e97f936294370ed40f981ff031a5652401ca0922891a0e69f806f1d3d189e1128ce7200e2944885405980b2497a27ec18d23d9134610f83bd0fa21da407280c909fa521c2688a1a89fb287c2658a22852322e489088a880b30d640958129031a0ed411280690176004c4018f8100b22ce4329826b255e1a1a02cc3b5031a200c2bb8059044a04a409580bb01264134825806900263e0414891d309fa2a4c52c8c530c46189c957868290070a4411283b5031a04a409580bb20ae165c27ec6852222443452c4291844a0ed40c68129025602ec02c809701360a2c148922d20962b6c401839909fa32543428d1b0712184227ec0690b260b1205dc4fd27450166094818d039a2c7402c80bb0b0233a40e581cd025604a40c683b5044a035414581eb274533a603482c48b030634ab3837480b304ac094818d076a08940348b3920ae2b6c02c80d51a8233a41359111244902ee39d858106f2417c05d45818b024442900c2a7050147b6a64837ca34b0b1c8a9456185561582247c48f0821463e08792f69abb35fc1788d5c87a74de410389fc846708cc1e9455f8ca241bc33f43738abe0dca858c5a517dd42a6108821511a9306e60d80a329a1414601387889f4f05ac88f4fa58a4e44547f94fa18dba530a7cad1230ee93e4638787070dfe00340088c489f0f1bfc18d8aec90af4b0442b80be9edb554c1ed4f2faa9e124266fc5a319bd3c7600b800f05162a4276bc19f124535be89b947d24c1077e2a381df26ce3c2c6694061858a0f1c140404380c2100c6b780431dae0fdc2008f9113ba3e92739c607168a171401e93cd25764ebc97f8f1c80c33e1c7ca8fa51eda018479780431dae3e547d2827d1ade00bc73987950eba1dd27cace730f1e1d343ca87df00c23cbc42e8f949ce739cc7d280431dae10049678f869edb09ec7b64f959ade09e463c8f6c9ce7010c76b92cf18ea3e1c2018d6e9be3198c05f8c9b0b8930be02592c89273120c0258865127201aa030c06104ca3e92030c06104c23db412582b90aea1a1484b49dd98ea1e343a481e500de127c93040cd8a62033463a406f8a6201b6025867480c3098c6b782611eda09947d280431dae31d43c7874d185e17a403680dd00c20b12036c0431dae09947d28c750f2a1d74037406180da37c41318d6f04ca3e941308f6d1ce63e44943806122aa277422a90bd137539ce0218ed718ea1e543ae802703ca0d04944406f82ca01ba617c2651f4a010c76b8531282501b6021806d04c2412252bc6532985224e03480be8f3b01a409492bc80db01b41a5c1c9168901b6036826104c605da036c2611eda010c76b806d05f639ca036cc2f01e9010e02184131f0e01b46f8803b17823e9c21884271f4241447ca406d84de35bc12c826d08263e1c0328043071610d421990b11f4d010e136806d008653144918f6d06962c7452b879d0162539c6f8479d90fa0ccc449404380da104c7c382bf058206547d38043084e37c4a9f8f9480db42a41368f6d04de35bc2098f870046463c14e82591e5e01242ad92d10f3a41ac3ae883900da445c0ac934aa31f104c7c3826d1eda09bc6b7827104b2008c7d28f2f071601242ad82c501ba01a403587550ebe41ac42091a7222e0c3c94e43f384de09b41f9515d84da09bc12c913588260e2a87fd0810dbe47b2858c2091f4142a61388fa4a11709cc02f4f7b90de16da730cf7b1cc24e2c741507ba8ae26ea823c4430811163639985850b1a540236bc6d71a0907a60f483c48f7318dc3dc50038dfe400a76fcedf084e3b9a4ded56f1379404e02486748f2314dc3c848458d362112749d2bb02ad3646a028d911d2a10ac7494ffb849a0b127f8c2c5055b0ab414046c78dc2160c3634ed3858a0964a724c3ba22a0b1248cd3cf06b51b960868b708d930a6414985210b560ee425346c798761b82246c70f0e2e4adca518aee88ef0b141aa8f9a88e7138c34c873907361b920c9cf3f1d7a0bc479240c38a92030c11e819287db0d4c1624197892e124c37f8707098a11ca0c9c1930186181ca9382c503264c742a3853f0d0a030c303922708aa3fc40cb848d0b6a151c2a4853f0d0a549c39b913b032a0dfc28781f50812019436386c90a7e151c34295270a3e16d423b8be707d91b1e249893f116e060c2699013110512360c98455263a1cdc2a3853f0d0a030c30392272276549c7f8854b0b6a0ff4140824b07db23bc363419783264c7439b85470a7e1a140618607244e143c0fc81f3032a11542a5851d0a36065c98592e100260fb41fe83f50502122476943ed83264c7439b85470a7e1a140618607244e143c0f981f903ea0654a938ff10a92147c2048455263a4c2c9708017210a065c364847717ce246438790468327151c29f868501863fc430385490a96147c24683b900aa489c23281950d921b541f684091ff6021403b807d03260f2c11b4ffb8dd61624131950287db11941dc83fd07da0fa47fd8280a0cb37e471582fd1ba12f965f2866d0cd23c82246c5470a7e1a1406186070a92152c28d82c520ca4bca0c9c6c90a3e064c59984c5088e) (q (ReplayFast.packedGroup 6 0x7348368dec81db100c1fb8d211902385a036c0ed090a25cc21380f500da004401c8e9700160c1c18082ef05f6405c7f08f831f82188c82e90f106322dc484040ed92e6109c036800b01ea121409790170dca3a5c18082ef05f63f847c18fc10c46420407b80ed29d25384995412f92e6109c0368485025e0c1c74b412f92e6109c036800b025e03d2060c097039e0302036c0f517aa121429b85511a02100c6d183e507ee01b481143e597aa05640af8bf907c9154624283070aa132060af806c8aa303d42428551168a073c1818e8c8aa300f42a840f592e610ac2428427202210bc7138ced190245ac81b84031b3a387c0ac80f5060651e270fc9730856109c80884850a6e0fdc036901e990325cc213842b202210bc713803d1d5a0f6c2a69037060e12164b984270856121480884131e3112164b9842f084e121477f8e1119023a5c6a5c0f90b2532064b98427085e3844a908fe104da0bdc7e04485890a104c2018d4a890b25cc2178baf007a12142a8c29b025d12164b984850826390a242cc810aa212141fb8f069b2f32cc84682da890b10bc5d78bd5190215442428f151e420f744019334890b007c081806509b6120c2428755251132062179041175f104c6e949738b6a2ebc70f89731902104c7874c8199022ebc70f85b512e614dc7e684031b2e0fdc753804b203532065d78e1f086e409c2da89731d6232048b5841322ce40b478783031fdd32065d78e1f0b6a25cc20985b5175e387c4b98f0f0a6e3a8c78784031b2e057c6404eb1975e387c2da897308062ebc70f85b512e6365c2098f0f0a6e104c78781591903404c1308f4a975f32048048431204e3ac475a826d175e3ade13781769d6b2ebc75180691e1e02fc0e783011fdd3ac607c80bf190240242189027175e3a8c0e78fef06023c3c1378d97199b057c46c4baf999a1b9601c812f83962ebc097810f0dca4af2640c03d08260f6c787854d205a03e46408307205a409c35685b51d4602fc0e486e91341320607c830726023a8a470c06905862382531c70f190116ae14d8a628ac316ac2b04c0f8536303a755c0230ee937c64d98df092db0a6c4b648238b2e208a028c29b00a113fe14d84fe881b1cdc20646598e1e3e1a1bbc65906ed25de1ea897691ff07cc8e448ab9156141447f4e9b9366338a503c5df1fe526ce1618d3e8d47088c28289b300d24d521b3c6a306cd07ae0f581d68747003c1d14729a1821ca22d0c5a1140d06461da81909d2315349654c818e263a42457c29b2aa9208e1ac8c808cef150433b48198a8e44ca106d07f041910f636d86d91d15103634c88ae835303240c1840d03521ddc3fd8819087a1bd44114e8394320a5a72cc225158d391e1ac86849b7f010483340cb8b1e032a440c211042608544404d3f81864b9a0d2c1a511d237e40cf8e7c9a3754bc9134ce986fe07644934bdf82be404a05cc01b017240f2542c307202d296693a84b50a4a050423e8bdf022d0fe61fc8eb714b23a6c75583f91d6e296474d8a851a7e03c4018910c950b33a475a8a851c8e346ca0587e09a373ad452c885d1d3533a65428e4714b23a6c13e826504f634fc72c8e8302ca0202542ca8514b23a6c1fc8eb70a6a09bc69f82591cb209c475a8e9f1a352a1652c8e9b005e008c723826f1a7d244e01d8ae887f329641fc89131a7d29662008a5892a309f44a84a5994b2100c69f4a59950a012c52c4a859d6a33a472385311d4e2a121f2ceb507ca2a167588e8287cb3ad41f28a851b7d3a7e7ca8b26950b14ac00e83f71d3e1a0e336816522510f9675a8a851c8e0f941308e8300ca0fdc0b286829d6309b413083e51c8d3aae21a8dbe99d309646748eb49d4f059433a43f99d4e3a6c1fc8e9f1d6220e43a4906b04f2098c7418e5921662bdc3df848120ae3aaa758c27d1d6a3a9c74d83f91d3e15641378e470a6215ec33682791d053a9e13183d50106449475b823d1cb23a9c6df827d1d6a09bc7238e830cda4142753c07d04de0f5404191251d6e08f4a138ea71806109487f8eb0a24b020c21a84271b7e3e04753510d886a109c6df94271d4d415e8a2831100853e0601894269ce700ec3444d1b84da3a0a674c3e50826391a1f2ce590a620f92639c0f91ce608f41404b63888620ea489cb6318e601946748e831d6a0594336912702ee244a639cb630802101c69f8c731d0633a602f823c98e710041fd8e9b1d3e008c407875f0fc209c474d92351c8d0f961f28c151d350f96010823b0f1e1d343c68749009219d42008eb5264e156c24f83e514b30fdc74f40ab809602ac9304a1ba13231cc90c4705a2aa0c9a2c9c26d237e14742c9936f037a0a6c382915f08811c162c9936f0d6206f40d88097053600e43ce80ba8b2700e42c992bd0269164e5678bc10392072c37481bd036246fc28f8545053625b410294d902d24f4456d86850b2604e22cac7d70fc21f64835875f24c9164e50d8374894f473c57784a6834f06040d3446383962d1214dd2b30b2a296401b823f05361c142c983b5076e118c84e470584de449214dca59006e08fc14d826f150a0e2a14dc037047e029c140870508060a6a52cc26d25024ad4382c7050b261c3452c86e318670ed41d989712af1164e56785928e3714f45fb459399d230cc1db905f01f209f492d95110b261c6a674c27b1867) (ReplayFast.packedGroup 6 0xed601089388753030c5cc403787523a3401b8d3104de38e41db8e75076a36bc01382631c9e19b43c443b7806e09e469843b5806e34c41d5c0f10c0e171405f830b25fe09e413191d307fa11947cd8fbe806f00dc6d7806507520eac136826118e50eae73a83a9006e36bc032860701f2171405f8bc108c23e6c71c8c7309822d8416f82e31cc500de1d58037082638e201bc01d07523a3429883ab006e1e343ca878f0e921d743a683b39ade0fdc74343ab9d0a0eac2198e8a87632064a2943ab8c0e0ea47468e852a5e0fe42e286a917890ea62008e850c0214fc5cc8e89235603e42e28597084a10f40ca42e18016017a150c0c30b850a7e0058e8285370bd417082f71c6905c6039817084170eac1d889b6840f1db449141f993f216e44fa41f18bfa4eea0f2c06d1e3d074616d90b5002a365c4aa419d8bb6179209fc08d0b3646a2059c0210f1100de29886aa8017002c01b823f0772100c200813f033a09b4059845f08ba0182059c0b30e26002c1fb8207092e10040e8803d001626ec93183da83a304fc059871300160fdc103849708020ed41d981d11376535c8b5926a83a3074409f80b30e26002c1fb8207092e100436e94d713750746934813e833b002c2018401006e08fc0ae413f801610042018037047e04fc0aec413050104fe00583f70802100c136813f076a0ecc831413f801631dc5bc8a8d18ce057429881e522d604fa0aecc6b006e156c97291bd0f1a1e543a4875d02ba127c8598a9914aa2cfa0aecc6b006e156c8de86650a62404c5368abd25720bbc54040b380d202cc92d413f8cca2e9c55e8bdb197d02ce00584032a2207e41038173256a09b438683b50766181c8b580b3073a0e7c0e690a481671c349978c3280d72204444887a80171efc059806b156209bc0058ac305362c12005c06b0f7e02cc5588a730016029c03587bf190501ae0ae8279027e02cc035800b033a10d455b419d88665494555413f82ba04fc0598ac3053609e4533415d827e057453f815d001652d40ae80b3153d057609f891b14e604fc3d9800b006e385c84a878f0e9a31e209fc0b300d61efc1db83b304de09b41f98a8724b601a40ce88ef027e4ca4340413f876a0edc38983b3073a23bc1cf8fa1165902ce03587bf001600dc1db83b3027e09b41f9925b01ba01a40ae80a70166080433088ef0ae252da0cec3b707662b3c34088ee82bb04fc1f9925b0f7e002c0ae80f91609057603480dd04da00dc1db83b30402198447780f915b904fe3d987bf006e002c032806b047e0edc1d9813f02ba037403482010cc20d6c140415d80161efc94d806b027e05740328037047e0ee4030415d806e156c2f48579086a21043cb8c750c0e2e8209fc13f014e0efc641413f858602ce0538c8308660824676406b8f7e00dc11f815d11c6019414087bf03a205745b388e3006e002c38b820b076601ac5cd860718ca037438d406b83a216d40ae8b6711da1efc47180370092002c011929b0e2e082c1d483b31592297c5bc8b6b0116181c63280dd00d201ac65c8201174a1d543ac829f054241ac26c87610be2469c09f80b310a242a40ce81f0959300dc2ad8049076646ca476c15d0f65238e0e888e311da2a7e5398a8694ff2b0c14d8adc94e703ec1df48ed82ba09e45468a7311da4ad41748a8091db05745398a8d060229b2471c8e301ba0efc0e848e382ba1efc19788ed11c6021448dc7bf1a0d238e1db83b311c523b61978037047e03ec140415d83a21efc005826f04da0fcc92d80dd00d20572100c049004614bc03fc55b00fd05765b38037076a0edc1d98201123631dc5f88c4f11de1a0456792b916ae308c0ae831106be23b248dc0370092246a100c037076a0edc1d98a8d150e29fc477868125722a041888b8e83a31efc0fc8201076e0ecc54f8ac904de09b41f9925b00d22b845468a8711de2c4434080a7159e074476b8a6c96232b8407c8a6695c301a406e80370ab6002c29783b300460124035875f108215ec33080f9169d2b263d98b95174230540054a9f8f7e2b2467d800b190610d454f4ac98f7e31dc0fc8201076e0ecc13683f3189e496c03480f9160a23bc3408acf03a23b5c5ab47b38f662a7e14d8ac28f7f09c413d8a9f001600dc5b9827d14e63aac3aa874920d60fec5c187bf15ee0c449524a9f9b4608e43d9827d1592002c21a8429156e2d4454f4ac984f6002c01b853d005e2e5411d87950eba2b247558c549593002c29e8037005e368c11d87950eba2b2411f806507163aac58884290db22b846204ac9959208e41db83b521392e5621a800a9593002c60a82710016368c5648433086a2e545d0860b0411385e21a8ba09b47029c14d82711585367618382f11b5a19146f14d018ac61a1a587c01f02be2c3a640c049259219948918a7697ff110c8694bf9896a16220d1cbf9034606847034bf9aac63fe25e5c22903a12ebe332899e973316949714973932a033c4ae46e589ae248a2a8c52721ae1eb437344858c462f2a076c0ed175d0f96a4e83db001e00445cc40f7822241b4099868d039a2ffc6a093d081db03d40768dbb07ee45ac71782f11bda2824088804122de03dc8368133228a147c847814127a103b629b80ec825f480414b40f592e6109c217806d1c2203d4242853701da36ec020916b1c5e03de1818e0705e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61627d84f903090a7e14f80210a6e08ea176c2ed0802340a176c29f09f631d43c68749258e0fdc660429f957e0a7c58982ed086a328a176c29f1626009c29b84051a060fdc66082ed04c62f5a176c55909f613e4027823b08fe0f9a14fc29f0806328a14fc427010e336a14acd0f1a8e10d46a6414b9db610d4773414580c6265a080c00d0026471a051d3ef26da10fa031c06908ba4bfc2e28225020204ac051896d028a2f3c0a58afd223a2b1c82681d708aa25c403a877328ee33c41fb8062829705140348101014604ac094845d157a03540a591e30589052e0428101025604a40518abd01aa01a46a081b5029625b40a28bcf052a117497f85c5044a0a7cab391bb05da0f6c93e851b0a3e4e24353847d0a160fdc2088f971c8e197a176c1411c050a7e176829f0a4a55220a5c0a3010a09b48ad41458202073457e845d00d204ac0948225014606cc313820e81470404095812908ba4bfc1128069040a05240a3814b02ce27440a280a3039a07242878afd0dfa0b141cf845506d60e8c9c89401184d05168df854508260512051c10102d20a540a4812b01460f6c28f8ca8814701a4112845d029204040b490fd058a0a5409589d1028e081497f85c50146559c82440a389fe028c145897119e10a56080812b025201a422e92ff22d618fc82c8b03071248f402c84550e8e072c0e6841b249e2c743cd8b0f028e059c41b82952b2e0aac33b4b0f957a189e06a82c4828b146cacb4101820205141e381ec892f339c0c58626828b475c080c497044a0214a2e81772ac22d2c13d826d19060404a468ab5028e552494f909112a90406641845d010a1d1c0bb8069230e4bfc1bf810118ca172c4cc89a121f22672080c45d010a05dc034826d190648ec0e7903d044a115413d8b4b230e5584162849725fe066c1b682ab028a1044074815923062ee45df804b101a0fe40218101161d320e22e80852ac2051c0bb806904da09ec5a5918728ba125c97f85c5044a066c3808c6519061024acb8c890a1649ec29195490a87460c2a18c311b21320e22e8069010a05dc8c3870118ca55846418c112919320e22e8069010a05dc8c3870118ca0b1497f8225073e0dac01e850b2455125e97f925f0c7d0a5620d8295106d01e603c8073092d31de1ac863e98e70af412b4c6ba5fe18fa633c355298931561628357010a208c9d34c4fa0821022620c40b22f530d64878125127930ce2ba8a2a98470aec4ab4c01867a0cc4478445188a24bca2b9d1cf0ae615425f8c2c5222a3192157c2af05892f160d2892297372e6c3744ba785c60bf40214a5d94ba0b125d0d10517420fe45d2c2ef00852e8617894829737552c3704a5d8bc629725cacdff1b3a37121b1d0bb06c6060449d4895924608541098894971f049401b400b801634022a8c00b0aa129660058a58891f002c2474b8d8016533205dc00b0175129e00584a695e7002c5794b8780163db242bc00b10ad28660058a189707002c84541df8016077a5bdc00b1ea9065e005819696f3002c79749178016245a075c00b01d52dce005958689df002c277409f8016027a1b9c00b06e52dc600594e08ee3002c3b8431d80160c72176c00b05d91d5e005875696d7002ca8c4b67801654725b0c00b25450516005814496af002c9a34b4f8016565259fc00b19192ce60059590966f002c6fd4b2d80163e7a588c00b17192c160058d8e95c3002c8794add80163872276c00b09d907ae00581ea9593002caaf4ac380164aaa55ec00b2ae92ade005955c9563002c8f9444d80161132555c00b20512a7e0058c349533002c7484a8d801653f2543c00b29d119de00586769503002ca7b4a7f8016531a539c00b19e5170600585c094db002ca5e4a678016535252fc00b297127f600590d08b53002c2d449f98016532a2d6c00b0b591a8600586a093eb002ca6749b7801633aa464c00b119126be00589fc931b002c84349398016459248dc00b1e1523b60058c0091c7002c5c348c78016331a444c00b16e1220600589ae90f7002c4c64001801600022b4c00b0ad117e600585f890cf002c463485b8016219a429c00b10b51eb600587ac8eb7002c3ad4479801611e238ac00b0e291c2e005870a8e07002c3814635801618d2308c00b0c21162e005858a9017002c4054577801615da2b1c00b0ac5159600585648a07002c28141178016045a275c00b09d5206600590de890f002c243444180161102208c00b0821083e005820e8f7f138ca5781948f6703e4874476d9f52305476c447b88f61a4e00586930e051d8617182fb1cdd1d6617e83f88e37002ca6980172aa11c5e1ac89008e2704648a74681801e41e22f8c681163a17c2386cb3723711a061a886530d02240443083a700b20e7a340c265167117c62f58b3900d213022f2c21f0b9a032442993ee88d7002c0ff82a905d903460058299052a4b7c007801701a211aa02fc00b0106017a2bcc5971299125e005822516f510f64d980be87734a1c8469154876741b4a9e931e806f0ee4742803708023a3201bc43d1c72125c698802125ca1e3c3a687950eba1e343a4843d1c72125c6988021006e3a3c29b83b907663a122b8c03d284d125e1dc84031d0910f61dc84131d090efe33283f8877300dc74783b9086a36ba1dccc151c7200dc747842712263a221dbc00b2889) (ReplayFast.packedGroup 6 0x2ae42c98ba3005e10f467e827f05fa315a404cb590b262e72334c0c101d509de060854b04ee19a2357d42d16fd19a607c8aea84ef03e4075c54b05422c342188b00818313d413b80eb01822cec334806901e62a540af890f00d213ec22d89068cd319a405f82768ccf026404b8666818303045c4827681830a7c07582770d5e2cec0608c6306062dfc6078592818309dc07586af167600e414f8c8f283e20243f980c117c650dc645881381f24d5a357c29f01d60c1463180eb04ee0a7c18382ff16fe30e45c190808cd30a7c15080eb193a09dc0e78c630d5e11fc97f89a088ff13dc27a89a709c626b2075c47f04ee0a7c4098069107603ac01c81cb274a43145508cc500465082075c06910760a7c13480eb154218a45a34269804600b453740eb853e13e427a8c3f0fba2054251866904d218a40758b30902711fc13b88371076204c550935704d329bc14f802d087a2acc27c84f514e250843eb87dd154e1d2440a84b50946438c334844315122a6c3cd826914f5204e14f8023278a18a43eb94210e9206144098859168e2eec5a64859a6ae511a41dc29f054220ec0118629084e5084a17483b8542109c55c4837853e11fc1508159106e2ae4213883a908f2acc1388a7490770a7c29c81590bee11fc41b8a9b04ee13ec27a8aa126ae110c5ff852126825584507483789f213d492e93c49027329c9ab8b408bef13ec27c84f5094a204440a87490fba17da3f8c0f3260111fe13b80f3260211fc3f847f5884e2d1a3f8c29f07fa2d04296840716b111fe14f8277054200b4a10843d080e33f4670842714b2333a13bc54b053e2bac23f8ac5005a10f4583862914d209dc381c307159518a627c84f5278a057c92e447f8a9611fc565854b053e13e427a862914d24f143ee881506061294572815922cd18a62a5829f005e10f4583827f05fa2b7a23fc54b053e18a457d941f0e9e1f7423f93c514d111fe2a5829f04ee2c1ca0f8807102611fa314c54b0fe218a43fa8af48c53152c57284f709ea12d45fc836116521f1456a862915b21c0c1af850b13d11fd62a582a1084e2c323f8c11318251efe9a48b7e8f3713ec27c92948da70a8414f843d19fa13e427a8c3f0fae1f743a48815030a128c55c866904fe315a331c4fb09f2198c3f4879b0da632da3cdc4f909ea199493b84a3283632b2331c4f909ea1d3c40a941f09461994670454b8a960a8414f8663193a0fdc2008cbb19fa14b693b852d0cca45f2331c54b053e13ec27c86630cee1e6c2008403196e2acc02583e10fd21d3c2178ccf0802507c67083e5086e33ba3cdc67709f613e46428c99080e2a5400e804b07c21fb43af87970f362a544078c388f3714cc13a86a78d562dfa33bc3f707f63262331c66307ee0a7c2a5866509f613dc27c84f509462044402842f283e322c6478443086e324c25a898e8cc70a7c2a5866509f213d43318c8509462044402842f283e329c65683e5086e32c2331c6650a6645f493b454b853e00a421e854b00520a8414f8c3f0fae1d2421a8cfd1976101c0c28ab88a970a841fd854b086a33f22a5c29f005210f22a4c43519c90b7e6708407154d0a8614f82df0a920a84303836b047a2b7c27c84f5018634fc2e18ad50cd216942518af510221f8ca1b436b89f613d422f8459141d0a861b585a507460a821b5c607053e152433184290b8a10cc66486df18da0c0c5c5854b06d6248c0cf94388a93152416f829f07ee10043538b990ced1a9e20083f70a9213ec27b84f909ea1a9c5788cb7011a1994251881110261f8c42c9437082a2fa428b92e90d524ac2353c40309f613e435392770da70f840258ab28d4f1fa43f388150fe650dc23f82ed17e511fe27c84f508fd19de27c84f5199e329c3328b1524ed198e27d84f90186198c20383fb152a321402583e10fce1fcc2ff92e7218e199e5f194371915198e14f84fb19321994331845f08aa08f434289928cc713d4331823d0d0a26aa331c4fb09ea0b0c22c85c5142e239c5104627977a09ac54a45f789620f822a2c6030da6171227fc5f726c910f627c84f5087911fe33284a288e7428c93b443d95f230fa1b8c73d29010b7e07c82de86d713dc27a8a2285bf181c16f80a70b6a2d142e281ef8df213dc0f181ef0de213d497f9229149e21dc46042df8c0e0dac14f93cd10764a0c043942b284e431c01d85c508c202fc35484e308e6066c16295030496098416f9407053e460c1b88b5905e630921b8c4f709ea21743ee87d9108e20843a684dd10d2199c625436ba4360af421e8663136602fc6f885c506d60d941b887be887b10f415e921a887b54a421e44058a962e62176c6071a7d0a7e14f8d0905da0ea466d42ed853e34241768d03080e0fec29f85ff157e33040c287e70fe64b9ca1b8bfa85db101458982ed157e0ff41858cc117f649dc3f8943685db0bb45d4847f17f650dca0587f488ff0bb45d4847f080a2c4c14f8d0913663a6c11e803918ba0bec1fc447f880a2c4c14f91f51a1110161768ba90852328c20183f708022afc6608d03281a49da1d1c4fb09ea117422b899085db0a7c684854b1732336c5e08b1308520bb21b5c4f709ea269a14fc29f17520dac58983a3084e244c66d43a3853e2ea41b58b13007641cc651436b853e2ea421a82ed8826328a14fc2ed19460a7c3ca87df2469)) (q (ReplayFast.packedGroup 6 0x8340f1826b09920ffc0f18bc709f613dc27c822b03a6063c1fb84552476492450a43ff87ee13245e380c10a9a0a84249807126b10a8626481d906fe006c37c84f709f213d45218a17031e10dc22b845903a6292445f822927c227ea135c20d03c603042a682a120de0fdc00783ff04d6102c233847f08e61154270841c88e7083406086310dee1bc427c84f508e6292c1bf86b90fee11d223fcb7928c22a9223ac4f909ea285c21c84570b722922239c4f909ea52342498a2888cf1aa497f847e84d7030427b84f909ea09ac36e922925fe52342498a4284d7030427d84f709f2119c31d8aa50c3e2de496c92d704d5119e27d84f709f25184233826b09cd119e060818f0712131a1ffc0c120de0b3e0088ca109c62db2150c2a108262e5a150c403155a0fdc65881850fda1e5c63a840119dd078e167840107ee100c20982a10036078c20983f707fe058c5c243ff89f213d41ff8817282d0ffe20083f70ebe502c6178cb68743058c65d41e3882610041fb80c1080618c437b84f703c613d45598a75153649dc3f4882105f62a241808a8f078e0e8455684dd125a10dc41643a18a9a1b7424283c709e22db422a83a0859f006c20083f70182153420182cf08260a840cf83ff14ea2a3c24282ef15050ffe0cf80c1283a058c6568c690c423182167c40107ee100c00d841305420684556816319610a865378b4116b2277458c426b88aa2852106c01b041a09ac06083f707fa2a5433b8c75054109ae06083f704d60a865678b7e84d703041fb878d0fc609ac6458443100a1e8493d8be305420b3c9488c9d0a8e0e8c42542cf81820d7499e8c0d05d20b441678c6308ea1b749c38c8e85430fdc3c687e304d6322c64982a107b710dc64e42a1888603042a38e6707462edc98291590d821b348ec862109122cda106c0c1041a097e8b58c84841b030412f820d0a820cec3f68797054232741ed85ff191616945db88330d821b342b18a3b28764e4c22288ec86771e6c0c286268543097c13887be841b097c27d8c990ab249dc3f687490ebe1e5c41c83ff193a14ac1508a95003a31d45bf825904da4a242bd8bbd18720cec10643ff84be326493b80c10a8e0f6c5cc8c8a87b703043f387f309f613dc0468415085a16646038c928543326493b87ed0f2e14ac13786a684d70304a1b842f085a2f8c64e8c930a8e1b64974425fa2d60302075d277030a2aca00dc0c101d62b1400d916b15d5006e1358af100362bec12f80eb158a030427b84f909ea0fec1fe8b0714d221743eb87dd100a205496284a315b2198482f863f026229ac3c3908d25fe332a00dc0c101d62b141358af104be13dc27c84f524ae04c400d803f03362b2c29e83d70fae1f743f188151042119c2518b010cc21374354863e84d709ac3a487d70fd21d3c12f80eb158a13dc27c9235159600fc92b8afb08da11bc289800307ad09ae3cd818524ee2b441358a6884bf13ec27c84f502b2097c578829f8bee129428894591021097e14f8b0102b203ac56284f909ea129440b88150ebe1f7491a8acb04be2c1c42e8431084a29a45868af515e6399a12fc3ff04be09b45348ad11d562b7a14fc29f15e213dc27c83db160e14bc1508811102a1f8c40287dd08ce2bec1eb800308dd119e0758ac501824764310924f09122ca425b8af5084e50dc5868ad50a8e1b6459b8603248d0f6e14f83fb15e10a7e0ac829f14d20a8440887490f3649dc568826b84d62c1a150c15909f213d4252429f8046042c0c242758c32042423a40eb81d62bac13a8a6907fa2bc42038b0704ff11cc63e4277811e142c20840558db2015213ac0eb15d613e427a815f094a20543ee923510ba2b2c1388b0681d7100c1fb8a6902c62bc2060c29f0a9603040758275158a104c38142758182152c0758275080629a213ac54b01d6030493e8b07053e0a84586853307ee1994578913720fa0612075c0eb0182100414f840308260fdc13f827704e909fe5ac852d168109de0b183071709058e27c84f502be058c0c240eb81f20304200840301d60a7c13b84670cc509de1fb80c081d70304201840104ee1d241fb80eb287a2aca075c0c104ee1d2413f803d07b6147c89790e507ee164c200829f030a32dc93b80eb170909fe0608403080213e45538ce124c20fdc65642778182164c200829f09f213d4408827719c22e443328303095231c40ac8fec84ef20e4060803d053e0f6c28f912f21ca03ac060803d07b614a41fb85930242100414f8809170a199489b4275956614b454d40eb8606541c32282f11809030613b80c1054209d4075827f0c5210c4a1588368c53030413a80eb04ee09fc01c82a119ea109c21ed427199109fe060827504fe0a7c31482a1081b2d4c2188b5e84eb09dc060854b05420a7c27b84f515d6327464986ad04ea207c95f84dc84eb0a7c1508c9d0182324c2158c8b0a962bac13b82750b264d340e486ae84eb0a7c3a482a1193a0304649842b19161ab413f84fb09ee13d459d8275190a110c5078a0d081a284a13ac4fb258e326418382ff16fe09d461c427f84ee03042a582a104fe2bac64e8c93152a10ac7c08c8a84ff19a4060827f155a0a840608cf504ee109c7c08cc884ff0a8413f802d08622ae421e8cfd0da60ffc65d4837884a335221ec29f005a10f213fc66904ee0a8414f843116be) (q (ReplayFast.packedGroup 6 0x240b28b308013030427b84f910ba1f5c835880508de09d407f8b2b20ba0c3c18b80f6800f006c07c8007030a056402a800309f213d491a87d70fba1f8c40288151042128c330800907f632b2004c4fb09ee13e4237846d001203fc28b860f082a006c01c80c109ee13d4093936122d2066c35484dd0879001e0c2815900aa014400d84f709f2338491a87d7100a001a0c2c05502c713e427a925d246903ce27c84f501e6129202ac051000601545ce83fb170903ce27b84f91022205440287dd08da144c1eb405180a203cc001805507fa2e12079c051000613e427a83fd246a1f7440a8279094619b461e4051803613dc27c84f500a22a9c02a8a75246a1f5c3ee8805102a11bc25280ff02b21ac202acacf0181014629780c109f213d401183d70fae1f744028815094a05645298acf003613dc27c8b91000f11bc07f86b08007015400383dd08120154001818500aa006c001819f01e620240f181628007058c93b87490fae067c001801b01e601445a68593246a2e42028c01b01e649dc3f48815033e07bc028820d04de2c62106c01b09f213d42c98b750cda128a028c01b006209cc58c811300a204ca0f7c16324ee078e3a487d72469067e0b1805509f613e427a827f033e2e741398c5102c20a7a0cfc16304fe015491a87d70e9206163cd82631799058e003805507ba10240038055193249dc00d87e70fe6199c850405580aa101c0b18ab9003603e40038c9d030a1d243eb87e70fe6006c0cf8cd5286e2fd467190e900722e8c5af853d278d067e1ee801b284e00e41d08b5e82c7015400d80a70c02058c929836b03de02fa0b1cc1f0181015613e805481d7006c5a38a5916a501560038003003603ac6478a95009606143f687e70ebe1fcc3338163192601549d280692845058e003801b0006323c0b1842b1676322c65580c10c42150492784bd090e1902075c003084e067c21880ea833f14d401191a1030903ae00d8aa7155a29645504055a5922cea003c0c10a9a410400d40038006001c40387e500aa03ac59d8163152a49dc2038c9881d7001c40387e50802100c0754055900e1f9400180c122d649dc19d8c98800f000c27d84f709f20a24237846d000e03fc28a83e70fd2205427c84f5094a056402a40f7a34e2c7a02ac01b0d62006c0608bd51675000e27d84f709f20154237846d0006078a02ac4fb09f2201c3a787e50fba0f7c1f085110961006e02a835f04d6006c0cf802909f613dc27c80f708de11b40f1c0070a2646841f040f7833e0d7c135801b005213ec27c88070e9e1f943ee92fb07bd01561af826b018208340f180550a1a0a8407b819f169a058c13f82de86bf030410681e300aa1434150819f00361174a978549018201540f1845d2a5e03dc0cf801b06be10d45af435f818201540f1845d2a5e0ff40cf801b283a10d455c42a1896a05043b8426b833e083402a801b0182117460f84351975078e10680550182117460f81e2841b0ddc0cf801b0852067c00d820d086a3352106c055041a137c98e420d80aa067c00d80c109ee13e4214843519aa151c36c8a2704d6334c3288ac280ab015422c943e80ab0154150801a80ab01540f180f700aa076406085470db6171c2d2837680ab030402a820c84d71b64464420d89ee13d4518943f08ae0834271943f08ae132427a8443135203dc0cf80c10c621be437b86f109ea2d7c65d827f147217bc51e40f7833e006c06084fb09ea03dc1358429086a0ddc66a8cc30a8e1b6460b84f1039a0fc463683b313c24ba41af8bea87a7115c2e243b381ee115c10643a3a0e209d21bbc19f003610a42198cc884d703dc22e820d833e006c0608429086a10cc66a952f199106ee43580630f0d053e82c814f0c7e3e4c91d8130829f4bfc89f813081ef03dc0f180c10b4a06ec2a3814f0c4244bc92784bd135e17549b2414f818203dc0a78457183d06ee2a386cd0c0616fa0a7c5a50a8e4e4c2e340f7841a115427c84f514520834221844501822cd407b819f0036053ca3086ff0e0e2dec21a8445018213dc27a81bb0a820f4c20b8a30841b13ec4c541bb8036067c0148ce5185633f413a88f71cb903de06084f909ea417c311933d03762cd407b800f041a110c22a84991451083699f841f210a147424291b88377030482f933d041a003c0dd88031cce078e0cf801b086a10cc67a41bb89ee13e427a92410376110c22a81e2841b4cf4311906d07664c7c1cc80590c7d078e24c8a42837713ec27b84f9211a28520cfc0c103c60e8c22b81bb2a5e327400d81e3041a067c13583a308ae06ec27b84f5146228e427190ec8377078c0dd83a3003608340cf80c119262f1c43983770c3a10b4645943b07b50e8e135846707461192233c20d03c613d413584fb167601a4041890902be2a52135c01b041a078c0cf84fb09ee115422e92ff263a32741ff8a1d0b72287a0cfcb3b033e115422f892309f602c444b419f818213ec27a8467126e06840cf826b1925119e22c82a189ea396a0ddc01b09f213d40dd82a1128e285c22c80b1117d0a8627d84f908be115449a80b1116506ee0f184fb09ee13e40dd82a108aa138450a42a189ee13e427a8a43142e138c22b8a4b0b8a510c52441bb83c6083464982a103b2117422a92ff045617140dd81d287ff13840c7822b03a509aea898c6283c7) (ReplayFast.packedGroup 6 0x17ec68588eb23a63e6c36c92ff03d62f048fa81ef20c647020f7c97f20c6381419889d7099627520f5c91b20b6413414f8268817701cc31c936480e718dc31c80730dba0acc05d911503de0d640f585d508ee089c304824f0bc21a820f5c073073202ec0f586c50c6e18e412a85d71b31095603982b30dba046c31c86370176445423b822724520acc0f780ef23aa45ac12f878306b20d7a0f7c6390c6e02ec387825481770acc03986dd0d8a246c31c826b0e6607bc05d83e30ca20d7e97f93c2851f41bc00892a881771ccc2fd92ff237e06fc0d994ed00d204a409580bb27f2325c2bb828112720a3c15e85b30832119219dc001050d0ace03986370c720acc88a826b0c9e0cec1318fa521410cee03987330d8a18e431b82b3222a07bc48d82bb04d64fe40e4932902ee480415685b314ce3e44a1342b380e606dc0e193290d8a1ccc15981ef123617ec02a893908ee03c414042b380e60e6c31b863901f21754162424f801e2f0a0f5c2ab26e501ce3998073108a474c64d869b03d64ca404b81c521424dfc0f7891b082217ec140864f29920acc5d841eb8e6643340398c9b273618dc6cb805923a61a6c31c81eb20be4c7c3c3916f2202175401994090ac225520f5c0730c6e063434d863925fe32bc0f5891b2812175423241eb80e606346578bcb0e66433464d939b0c6e365c42284c900b21a6c31c92ff06d6240432994e303a7300487540738c6e18e497f81d31f36093c03981d904be1b0c0f5833b06be0dae338856518762cfa1afd49727850cee0e9824f00e60764657818b0d8618e415d829305be1c3c9fc85b308b24cfa16fc6370c7209562cb8ed083d728cc03c913c80e72b3c12781d30c6e18e439981eb05be01a409580730d86104488a85d508ed01ce2538e5900e6161412a8280862f29fc08d42df849e18e40f58a6b03a61ccc866916f14fe1b5a0f5d33d049e074c39990cd0c721c1c387865127f2193c33891cf0ca645bc0da81c103d61e1c3ad820508d605042d941eb838206d4094812b0176004c64b81eb0502095c90082a7a28616ca127c1d30e664ca412781cb239e1b9c34b86370c721ee4768424f854e098c15381d301f23e6c31c826500aa3fc416284c1055e3fec12784a718f62a7c32881771d250a9e15381d31f360b7c07c86370c721ccc140867110ce0b143dc91150d2e16a42d942df854e074c31b863905be30dc0788f9b2142024c3dc805514b90b7e07885210d2e42847c08a071b3211da153c1d32652499c55482a7012e2a04850828083a70d5416f831703a629b455441d38cf6015407c86730c6e18e439982c517e244540e98c42862f0b7c1ac8733219a4bfc92786b119664f0a16fc3590ce61ccc86686370c724bfc18b85d508221b0c0ec905b249e0b7a18bc35506b219cc3998639062e2bbc37381d9209a1a5c53586c918ca089c82a4317869e2f44130827904da0d6433d86730e66433431b86390d86246ca049115278211dc06e8227062e45bc64494b2862f18dc97f8a3304be475416fc49527850a7e112807914ca1902001c0030f090a260018b2e84ff000c3c0427580061d42139c003106109ae36886c5082109a62bc93c284bf523436e8bc6841b089450c862c83df121c1db41e39c1236441808bac83a71b0c208419f8e661b1a0c2cbc7044a05cc0e981ff00f1058e024855b0b29049e250887c81ef01a446f40f380aa187c32140eba37625c47f38a6109a2280c4ff890480ab18e431b85d500aa03ac48d845d27e64f0a075c35900a903060b4816d0b55015688886390c6e1cec2ea84110c9e17ec30380551b3241041618f81258231cc1c540558c9e01461618c11012e4b048508a0b0715006e0c7955680130dcc55a40078a8218d42934003818201540038009005a006c27c84f500a2057c25288150fba0f5c29a800319fa2f045ce400387f6000a028c0c100aa014442340c180aa014400180c107f62aca060c0070012057c0b14055800e01540af8051001200b472e8161151209b453a87e10f2e14bc5264055800e002401684f909ea497472e405187fa000e00180511536001c0048055170a058c0b082791879015600d9329018101460018007001213e427a815f02c612945c288150fba21741388cb68013000c00d80c100122f54642400987ee001c1fe8a9502be19dc00d80c109f213d425288170f2e31d49948b7e800f000c003800916760fdc5a04009803600240de805111261bea028c01b037a015400d81bd00d2464a004c0070012006c02880eb01e606c400091a281e7001c0288069003600e407589d1115d03ae00d80c10126025456d880b20be47645ea8667191e0e8c606405180a201569bb801a80a3002400d8039018213ec27a81cb171a112c0a78a0e8013000c12f80c0800f006c00380090072014402a80eb003600e408981bb003103ae00d80c10c4244bc001809301320254385880b09164e946588425194d0156118822b2729014627a899a8013006c07c800700360024a958b5f00a2132421380ea80a3006c004952b081900260048a6f00062d041ea801b09f613d4a1a805116be08f45b18177166202fc0b2922907a62422028d43f00062d0422187f48013000c1fe8b40800f000c0038b4107fa001c5a6826914de00245ac80f302ca09ec5984009800e29bc1348b4d01e6)))) (q (q (ReplayFast.packedGroup 6 0x25c988852504aa0b748788a8700220534444908887cf45f418943e382620fe21efc26b22c500a60148023005e343a1edc3db049a54da1edcd4317a6349a1a1c99311ae0d0c4be43d3a1320fd42b6870487670ddc19780730d0a165c1bb439b8806564a0f5d1cf03d633721bbc32f1f3652521b6c6c30d9e1042079c60b01e50586549911082af513c401919881e300cc33580f10ea643bc0498576817709ac1b6891a80ab00fc2a793fd017604d2028c7010e1e1eb44e2401b82ae006c02883550c160e6c39d85fd04c24c4c0b080550ce60e7c238854d0811058600d82c321024aec0ab805106aa17ac303860b07361cec33f94a70c9a45249c88c110811055e13c805081d75184310931880a3006c2f5860b05864be434291110c9a193c02a82c1257601449c8401b857a182c16180eb2582238c00d80f3a26a0a0200dc2c30c0e182c07580bf222217ac97c864f00a2489495d868500aa19441608f810036021422e840309ce53640b040eb84f2117422b8359065e0b042f58607057a182c1cd873b0cc20b0c0538409007a157c1bb826d19c64b0405f92bb284e476c576815710ae03cca5386e9098a03aa079c91b0a9a03ca1bbd33906cf10242a68c4e81b700f42008fea817b0b0c05f83f70c1a036c1f980bc81b70b0c960845717fe026487083770a4203a41fa8489137e0af442b40bd857a0fdc16183b307f618342fe92c1017a117422b83fd07360f4c06d82c106ce299c074841107b60fd428d852307cd0f6ea2e815506b50d9e1cd83fd07f60fdc22b845d017a0ecc2fe860d06ce5174979436785864b041fa851b0a4615b42b483e307be0d9c1ed43d387660fdc1fd860d0bfa02f422e83fd07360f4c28d85230ada0fbc2b483e307cf0f7c9ef89ba87c7516c4dd43df858608f464492bb2582066c0fa81572a920f6c840854304d618fa1edcf8d156a1b0c31e43d385820ecc1fb82c3047a4b0405e845707fa0e6c1fa945d06b6024c00781551622299c0f143b387fa02f40bb845d07364bca0b0cfcb175a36440b088d2817b115c1fb83fd058600e41d9838b017a0b0c05f9155037a1c2c24582bd07710ece01c82c3017a030604980c114d50e6e305845707360a1c4da93f508ba0cbc02a835525ea538a1cdc2c325810dde2d48bfe86d7104434e8a7e8677369c722842f1c7d0b6e6db92591b550a9e76f8eda852f2284093889e84bb00849c7424d85f61d620f8c24d0e2107463d689c514bd05d6092838d006d047607c81750c462a5c0348175023a02940e8851d1296116c8db92ff08364d6c0988dbc83a3485c0bac0a50c4619cc399834f02e90476052862327ca1ccc339811d02eb0b6c08c801715b904761a793e4822b10242b4833a814b188c87886dd0db60a5c0e891e7009a0a9c19d812f03e232f41b580a526422bf41e58115023a05d44dd40a586d607c436d862321e20a5c0e891e7009a0a9c19d812f04ba1b74368839d264a0b4c1bb82c5098201f4ad193e92a062a4406a94010e1e27e4052437783a20a9c1b581f108ba098c90c808513750dae13c81f18db6188c878829703a2479c02682a7067604bc12e86410a9e1b74368891d08120dac18d826104d607c414e834d026248bc491935b07360ddc5b78d3887373a5474c84371b610dde7508c15197202c46d3436b8c4607448f3829708120a9c320854f0dba1b4436d891d0502092c19181f104d50d9e190831905010cee041840901fa03bc22c800117c2083a12ec6db01f20972153c6dd0da21b6c0e8891d052e188c87886c519a20ddc31182db002e3c0c8f382a7081245c408d42a78c460b6c00b8f03216a33441538b6b07fa124a153cc910235074631182930c7201cc14b86d10c460cec1b58bd1072e0e6c31186d1052e01cc19d836b05b61b1436d863917a20d940e88017072e42d466887830dba09ac9fc8367054e0b121b3c45706cd0a9e0428263056e07dc28793c283a30b6c00a90b519a21e0c20485690a4e0744153436b8c720eca19dd0f101060afc204839d06d603f4077845905b60cec5b88686852f188c2a683b3052e0b6a1d9c62307471904329834f05263b421d0c70f0bfa0abc8c2439b8baa30ea1bbc88904b90dae07e80ef14e50d7e466833f11850b6614082bd23890a5e008906e8527165c8f3425d817e04be097862307320b7416c80170da21b141cd92ff04ba0c6c27789170bfa126a12ec12f0732188c16e801705b20044437933d00e64bfc59e928a84ab0aa4149412fa5fe01cc097886f0c460b649458623025e0b740c4933d2576339a097c2550a3a188c8e9869b031a04bc1af825d052d0d7e11482b9068e2cb214bc29700e64bfc4dd42b382c60f5a14bc29700e604bc1ad82d30c4611f491493bf21050a5e0978073211a0d6a097c18d0d36474c12a854f0a9a150428e807325fe188c7cd825d242a04bc1598263052e0a2c1af8cd105b642d44778011137617248e78b43153e4bc21afc55727d10a5e8e992ff17ba0a5ca55801720f60b6a159cf9b24020a0416287b70e6a0c8c14fc5fd082104be088813314d600cc097425d844a457c56d94c884ab01cc90b424f8d821b340f584110bf2151c9b241ef80d2097416241eb8c3a151c05dc64100e718e403986c1017616f49fc85f881771ccc03986c101761b6c31c891b0c6e1044327943b2452) (ReplayFast.packedGroup 6 0xd6489344bd89e647ba247c3870979069616181a482e30d3c247415382a6543a0a3c14702e1002e327800a85ef0bdca4d4255801e1452012c9770049026e04d82548acb093c097425d805e0972028c5f500a115862a6935889970b0c265455f8b5a149a2abc0492365152e43f8ae08a933124208454587761ca20d4c4d30351150e5d391ea8a7f05b43ab42e785ce0bfc71a42e587f2010c1728ba08a7b18d4a1d4533878e13eea428ba709f6375a26ac495114101d603a877280a71354029452f8e463832296c15f0755145e15c82568933196424c4515802e025c548451385fe0bf4722407b8a5e01ea152c0c7043e1cbc9ee89630f9215d43d382a5050114468a686570d19142e466833d126113ee1738dc2877311641dc840889f30cf44c444f7872628fa27ad38315610dae222836a82cf05a40b6820e805300a460e8d47003a372203cc13502ce01e2279c13100e62c0a277c51b0a46193c76844e397360e9a012cf2d1b92009471d4241801e004c535824089bb194c8cf447d8d2611f208bd343022d134620d92ed0839132e2ed85d926850f8e9ad83e2898f1cac3938984897b060490444b7a10a16c455541bd806e30b417d88e88363450404b81b1037a2ddc00c8ca505521102258c2791f69128e25193c4895300dc9ce82fb05ca3b1a229c70f016a114a01ac035007e05da253c17724f200c459e44a58c460294321413f803a14ac09f40558226188402a44a38fc21d7c755449b9206217203dcb2723f2397203ac07500f605aa1f6c06907d912661e38c52856b249415a44958162248a16ec0171e3a0b72249c68d1e3a2dda247c59714ad122e0988b9f075512263519303125d1216098935b292a0eaa17cc5c50ca627d452b42f785f20bdc1fc447f9eea06846f24477817a102223ac60701ad09de22a827688e735746a144719bfa2d446fb446f836606fc107406d80da3aca236c08f28ee4f040a0848e88d700bcac14467805a00ac84d44178162464220ad2a712b50fbe183824d07dd041602781052591103607a903486ef10441b48714801300246014323860a391218ec30106060fe2143c5c308ca169437541a5810611642e281a507f60c74480841526f60a1a18ec0d70b8a069407c83fb0186170c2d284ff252601a40e88203137601a415f8df711de286c3668a2a834b020c06b84090b2e01a410192f281af104c69f93af2162030c0e88203034a0c8c2328bfd275e17149498bef0b460fdc85886eb01ae0c7423084030802249403083550c822b9a18ed57d063a1b3436a8194864706945f785a308c24ebc20180c305c2246c3204233962e4ee20d2c4032b2611842e293af03a208cc03482bf01fa03bc1918069080247d41018a2b057e01a412786cd22d6248c0d2826929290c8e36d89b7224e5254191934f17410c8e191932a84671004201959325260fdc9d790b1040611945fe86eb03fe07dc35d8ff10c222184ad442098ac615a420441d183a2020ca9782e103a20ddc034813103a20ddc104952f081a1184949823304e2300a119c545046626cc10184e925fa030c27f88c7010611642048415224e01a48f4800d0022189416e865d11de398220ac28105761052206d34f0826300a1bbc1d108b226cc03484c9040616d420680c3041254bc2a285c5252608cc8a88b93224e0ddc15d8069184655ac4318a11147222b4518440d83a2020ca9782e083a3080c23285c52a5e103406185450b86074432884ff0b4a449c11e841717fa036423b44178b86169427f8545047a2ff45c381ff18bd080e22f84170186181c69f931d040654b427f84610e6e119c36d86df15fa44fc28782c503ee3b4c5f892230d0a23bc1038b9488cf4c7422f8607040634fc2da846708d61cdc28781f3223e43f422a84f288d7117c20b840d2a5e1a12233c45f01864c7430384ff1a7e08f42338afd06aa1032233d29321ae1cdc2e185a109de09b42308bf103ee143c966934f1569112e0428772882f180429f841708be4b9c4e2844b15fa143c0fb845b858a09949cf444b88be18042cb840c882f180439b85c4882b455424483b8881b346c2e244079d960d6a1f9c8cb1335039e06380e720ea49121f7c40108060fdc7ec8d7f07de104c77443ef87563f24025823925921d545d087490626200c7e943ab87e639dc2038e7f07de3a041d58d2f082611bc71b43ef87e639dc22584071cfe14ac1f98e7708060fbc697440787e6100473b43f3881a09c42038dad1cfe105c29784071b5a0fcc74083ab1a5e21743f08797080a1aac71b440787e63a0430383f31d02101c22d90ff01f254bc3428194880f116c1f98e8121fe17fc07c952f0b2e06521f9c41529f2119c1f987d90e9a1f843cb84351b5a11ac01d840722320fe2235ce7f25ca38da233c2710819116e22d8dad08ce11ac73b4467882638dc2338d2f08da39dc2008e7f08df14c41f7446d88b636b4235c4331cf90fbe20083f707dd119e22d8dad0756100c74084351ced116e22d8e771cfa119c2188e8088cf181c23085c501f22f045a282ed2576093c8e982dd1741116e21e8e7b1cfa47d42158e808897104c71b443d8132106601e86888757100c73b80c307562e646d68417885239ea20ac4031cee09bc206cc151c6d101e13882591cfe504472643f38a6a0f5a1f7ce7917b639fa0a6c3651552)) (q (ReplayFast.packedGroup 6 0x193427392db094a1c7c1cf464d81f245ac0ec8bc701de0afc5664643882a033c1a144c78e5e131c4c3463da3de18fc557841a8a93023c99f841d0f8a05041078013002e152231dc0f523e116061ca85808c5b01e41d94053857e014a2fac69d1665027e2fa931e81370f1c088932506ca06fc04d809f05ad174602085d08c5301042fa462780e24f0a312c60b08ed188631a93fc8c03376c79a84351e650ea66fe83a91bed158e07c83b68a833b54773450b85f60b8c73844ed855613b2182c30507f20c0c693430586020c146a7435f86be0d0428540078a82165c00383fb019719048f7862116f1001e0658597000e09ec4dd863f25fe1212238c59708be11c20a5c14b1b8911c600392f281970ae406584710e86158a238c6250196165c1fd85411399032e06586dd04f6001c2cb82bf0c023e6c20080bf066a11c2065c27b0b2e0fec87e91ef019518962cb80071375180613d85410b2e099490b91ef0cb5032e2cb80070a82032c3108b791375158e30585970a8218ec22a85ac862f04c40d2429381f24bc2028c0d92b3d001e20085970c7e2544003859704fa09ec22585410b0e43748ec86bb00a208bc03c912b0e72435c88184c3052618746b48b57001e0c5a003c0070c02165c4a880790a8249c42b18051242e19048f7912d0c3a2adc30493b5132e46dc39b845513f233c2304c0790f3a40fa2b1c95100f209ec2b1400792a201e413d80070ac71dcc0878c9e800f01a44a880790c021b4436285630c122ecc1ce82ab051a001a304c5970a82485c4a8860380f24fda300c5970c7d17fe31e89710c3e0de22fcd0cf28c9088e10f8223113d13ae4c0898688cf087c10a888e84d3173486c917e8423119c71d41e79a660bbc6b04147a39e13aa029c05900a6051a0d3c87510e1051e39f835504d1016602c814703ce078439f845515fa51bc50984c9146e1ff40d389e683cf2674390814700b2083422a946f131626640f388512465069e1aa900c828f248c4ce805311b201640d38211028e2da2108c1251285069e029813100b223641aa83ab04220ccc0d389da84230d540298131075623642fc83331252069e32992ac828f0ae48da895680b30d54029889911b24bfc11a912b06fe0e5c103892304220ae44ab80c701ca1d943bc8211266e069c4ba4053828e014c031892280a7267458e837f0bfe01649428899134225d44cd868f0442014a2ffc923028f17e40cd8357045e17c415c89a1028e17fc12b8c548bff16143278716828f21ac0a345f9933a0ae44ab91b51131125e03c84968bef18fc02f43158b2e0d54925413b83020cf410a838d02760b2418a83c10dda1bbc3e0848e81af181c06b45f580f241b22f7d17b23020e722f0d0ab00f236fa1dbc3b70b8908f60af914a81af035c11e45db879e08da2ecd159083d049e09388a08baf4ed434d89268b930e4c5c745c78e66163484f45c382622da41d545bf80f248aa2dec07928b916d690f8cf087c740641f141f18e7e07c21dbc24f017d0146028860b0b2e334c36683b68217042c57b45b18a9e4c6a2d5c079193d168e299904e8997132c42d4599842a133c56b457980f205da152c7d1054a1da48fe44cb85ae132c59c455782da08da121c04916ba090a11ec083047914fe2ad85591e9113be277826f1e4513be04282791fb60bec1fc8ba700fa4c7a268c5372755069663f8a2c8107020c0d241df83b22f12041c08305c20b0c0ef86c10db61b64246891b14f1077e16181de81db03b4716447d9172291c445446d82224874173c07902690b965d082e505fa0b9a151c99d041b16e44d041e18572255a01ac1e100c600d41068d6904de1aea106ceb703c308d43a1850f21fa459c0f041f1a7f21a1a08bc11708f90786209845504e209bc15c82bf046a1d0c28790fd2a46549c16084090546078410684e103e10a8e2d68c20841b11b426841f191b2081c70741d580f208940ea41ef909e465c15141e1875a36f417f92f0839301e492f418580f206120cbcb6f032d030607c80c1285106ce0f0835a832f347c4688d9e8317005c58d412b9fc23ce46c081298ab6155a03cc07906a604a4264832f00c6538a094c19700f20d4c0b4835900c60894034896d223a41340eb818b031e06cc0f882bd039204a409541c9a226171424682b6836708940cb806900f205a44b681d7031e44741a9835900c606cc095860703dd06ce0cb822500d201e40b4896d03ae063c88e835306b2018c0d9812b291e1a5c82a412b92e218fc09541b387da01e2095d01907e63ff2094c19700f205a41ac812902561ba457781ef04c247bc1068a90832f01e429f8069036608940cb8001234602740e481cd07ee08f408d419780f204a4095853f1a8205bc2bc8197013a1024998841e832f01e40e68129025614fc06a83590366018c0b483ed0bfa065c4cb407980f20ae4277457baa1a1652288cfdf05010cae288832a80f315e42bd8e4700e621ec094857b0af213bc723822500e60164095839f01aa01e486d8773159e480414089710b3210242d0c54d2a1516668aa83f7164a01740e58bac89df08942bc857b09de0164723933d22a61654567808505011656308867d04ad05e611281788af702142bd45798b2e0894042827b0af115ee1128579a1b605122bbd127032915b61bf922512e114561c6892289e7) (q (ReplayFast.packedGroup 6 0x8846c3815f0102098479d4221813208f2100c0991f66035c07a8ffe8133088401b82931fc2080421a8e0701ea026473982fb1de908061498fe104420cbc7ff86070402381c14a84291fde1694419840518050a5611080370347068c0ec89228527088401b82fb08263bd2110c22105263ffc01485931c0e089c209822085274c24110c29304364d3c110429380520a4c303930101061712149cef51ffe118c1498fe122d60bf4800429388623fe2110c2211fc1097e13c8126847b09e47d941eb82be00da041c60701ae020c05f83b703d6530c0ca42219c0e08842198ff884433bd406b8fb304420b8c7bb42218222088401f82e71f9d0886088926f1dea088410d900101ae0bf47d9422199864dac10dce071dea3ffc9a4878d0e9203d410d8f5d0442089e21a8fe08443100c1fb90851b0e3fa421d804b07c2120c21b8ff507ca3fe210dd3490f1a14dc01384351fc2100c02083f71b0e3fa402584d90cea10dc0ac8ff907ca3fd498f81091eed06c601c81b084033ffc303802904020edc800420181ae181c01486310aed049e04282c10442182c03b81270cc21cec888868500360af42f585070806471430586070c02052c9cb878920a24812093c22108ba4dd422b82c300ca049c100899304362282093c2bd08ae117416188ab00ca32d43e887691036049c100422185825254305860d058211744a685eb03a5080622e89ab13061cac16180652926115c100421da43226ea10dc22123ca21c2106c0a50c7d08064c1889f22ea26420ebc04108d9063e48d863e831302c48ef40fb843e031c07d417184b20c920aac52304a6191208ed2511465045615e928681fb12a414d83ab06020bac76240fb854a4f7207cc3ef075503de29d84d081df0d642cb85a10d090286006918e80d30dfc4b89161124d017e18c94c8805303bc02f80a100520afc041845f00d20ecc07e87331736132407b912102e223ca07bc37f0bae3162077c0ef08be266a077c0a121821f3c426805f014200a422f8069058626746118c330be5017e050802900be01cc07d80ef0dca218a077c0fb00d200a402f80730262028415f808301ee117c61a851501de00dc08e86730dba0e741358d9101f21f1207dc06908be028403f802900be01cc05080690a2a0cf437988c481f34f248ca405f80be0b0c4ce405f81f6117c03488df1356127c4d1806908be237c22c80fd00520afc04180f701f20aec02f823c81f703f4050886309ae248c04180fd0142218c12f84c908b200a415f80f701f601a411390e101f211c40eb8dfd1cda1b4408a835a81fb028401482bf08be01a41d9949306be145437940ef826230d41d540a1857e25fa03fc33d11bd00a615f845f00d20b0c4ce807f014200a431880dd01de235446f93a9071e4482077c33d130651cc10e88550dea3dfa06ec989067a2392050c2c3133a23842dc84f880530afc034807f292a00a4893407f8052020c07b80fb00fe02846be8fdb1f8603f407780f7010600a414980f91bfa116499f820f011e14e415f845f00d20b0c06e82bb224e26ec3a28155254224e40248600814301fc0149127031101fe161899d041a0e8c3308029010603dc07d80dd1afa3f0c07c80fd052611c46fe82a1272e080430082bb077100a607c85f70cc2020c07b80fb04360b8415d826d04c211a401484af014201fc09b829518161e2417485551aa502862fb80f908be0afc07d821b05c20aec136826108d201a425786730cf20b0c4ce808301ee18ec91785a909922b4c2aa837508b225c40c7407f81ba03ec07b8083057e03e413682610bee11a410d8c8909e2198401480a1009201fa050c5f708d203e415f80fb04360b8415d826d04c212bc2aa86730cf216a420582c3133a020c22c80a112e60dd42dc89711e79155615f839f18a6465422c87b489e3046c68281290b6a47741d381cd0e1112be07d80f7005219cc0418c890cc20afc16180dd097229b4605863b1a0a46f45fb85550b6a11642f380ba894b0a2c48b446981fa03bc07d834f29920b821d1c2bf08be01a4161899d031228fc1d189ab0c0a261a1d1c8fb05631adc1c7958e84bf03dc07c8f8a8313117c0c4418f84be43b40c7425fa24223544a99489131108f64c18959132249fc4af92f084673c6c6e884351df9017e034805f06b60474158421b800e0b820c7c983031e086c46f418fa8d208ca0c4c2c311c2252430940f794f203dc200805f0d09055e31392f281ef03dc07e80ef01f245ac234825f041e063c0c4806900e60fdc22f8ca11f0903de23482bf07ee1164041845f01ee0dfc53c87330bae4ed4373908302ae13a207bc0f708d20afc8b5845f01f608f426486dd1386069211ec92301ee03e48b580fb074608f401b43a3857e01a422f846907ee116436283a3094a19cc83793c3001e03ac35085ee81ef0afc034845f01ee12bc264912111a912be8b584af006e01a49ad44af88be116415f806901ee11a41fb84010d8a0e8c252867327da41bc00786a10bde4c649d9912121d5129615f83f700d20d6c5f38baa874711a436286d10826153422c840101f60b0c15d95930b5a12bc1d18bec88d30afc25283a708be129427880f9057e45ac1fb8083080203ec2af8ce908d20694470455f8a9a1164161863f16060e2433c82bb0abd12965b680f9057e45ac2a6845908be) (ReplayFast.packedGroup 6 0xccc17042b1803e3baa075c65100e24fcc0fe93f1098a03aa150d2c3080618ea14bc0ef0811047e08f801884bb11bc51a422f845e0d4c04290da831f139c864818f09d1089eacb80010811084610f82c2839f11ac12e8210836f06dc2788b44836f326c5a2419d973e55fc01b414d85d2399200dcb45029a035c0e7822725fe006c2858261078e0afc0ce84832236095455483e9031e35b44cb418f80e647ba0a6c01b04f609e41e3826d168a06dc0e780c10386029c06b829708120f740c7855305460a8415f848307d6411c55d83f3029a3aba150c06308aa48f491d871d133a0dfc06b832f073e0d6c5028b71018a0a843f7919113d50a861ba837705620e8a116c22d089d063e5a281cf031e48f431f418f8036142c1e382bf033a120c9cc818e852f006c2858261078e2d140e7803d083253d412a84830e0248ec15f401b85420a5c3838b45039e1d0400d811d078e02f41cf86a50d3e4c644cb4297a9f617f4306811d0e321264208402980520a5a113c029044d06c601481b0844700a411144678052119a0adc02902b5016e014805a8a7b00a42ab40598052016229dc0290bb514e601485c288fb00a423e41178052045a285c029109113d601484f489ab00a426a448980521222283c02926850ad601482b488b700a422d428780520a1a27cc029176513c60148564874300a41d044d180522252157c029055d13060148e5a840f00a410344b180521c6a035c02900d50676014819c817300a405c44af80521302148c029052101860148060895300a47f841e9805207a2246c02918c9120e014892488e300a4455446d80522c12234c0290a950656014819488cb00a45fe445f805224fa22cc029116d11460148920889f00a4441444180522da221dc029260510ce0148d6a885700a4a1144258052221a162c029058908de0148236880b00a444c43ef8052227a1f0c02910f90ee60148890876f00a445843b18052222a1d1c02911790e6601488a486ef00a445d4375805222a21b8c029114d0c5e014906085d700a444e42e78052226a170c02911450b0e014888c857f00a423242bb924e175c37342a582be343a14dcedb060e3f12139c66f148106961398370828f26ec014814708aa220c0d2822d93ee26742f29345120d06964dd90fd22062bf2089d093086e4c1a03dcf7d0a16150202bd16b02ed011e05f808104f200cc20181130c0e151c0238faf1f523cc491a87d70fb217043a488050e9a2bdc9938fab0cc2015ca5d8cd31f621b342b4807b1ec2188c99e8d0b1f4d01ee92c842509023eb41fa844f0a79011e019840305c6011c017812f00f63c92097c033013d011e2a386070a623ce47b78b2720be4cf46618839061e41ac116804702d6192c386848d0761044e2018fe31e7a00bc03d84b0817f044c01985ab24ad020e09780831a2a351401380bf1b020a9404081a522d61534837803700220bec1778d711abe188c61492171aa619843c441a5817e36046a28d8b05c20bc414d412f857e02fe05f8c1504da351206dc159062d02fe05f81a502ee236205fcc151a8a00fc04f8c151a8a2b3ca6d40838106047415d8d45017e362c18382fd006e03046b840bf81b618fa041c029017e020c6c482bb0586072c01b82e11b1604bc15142e1860e3512097c1cb006e020c15d8d45005204bc1778d5e858736141618d81010610c46c442c38106362401485710856360a041c2a50c0e17140e8808285770aec4898d83084e0afe2098d8081b7036c13682bf006e030406d42bf854a020406d86611a8a00ac3c482611aa5036e15280db0d090aee5e08d8881b7006c01482bb1a8a00ec2b18d89284e360c06d84271b010aee6b8823d22d630546c042a5800e362c1388d4505fa09ec6b8429b806e075c6af423d85f600da0e2cfdb05e23daa0a3c45d13750476a20814703960b0c96086070e6a0af40e78457023a097c305915d038a11dc5ea8009879200220a3c60705361ba439a8aef0c6a182c0a3827904c218942a683f70ae5051e1618607053602fc0a3948f00361a6486486e9024e08f47e580bf25fe45ac2a68f8d21ae451c4cb429b85860a6c8ae950725760a9401e906f0e6a181c8a48a9d06ee0b92152c29b0c16049c23b429b85360a8613c862485372f5400d86070586452405f92ff017a11420bcc149024e05e214ac5310a563bda149d3510bdd09ce0039044847b0cbc1d9862d2261089e64d83990aca1ba2110c0070501080660081a392c22362082c6150c2e09ca04cc52b003a3a7a04ac4412439007e00f84751ded007e2018d4508020204295801f1b8e00741fb8eed0d063b640d1883f01320254778409984c202042018d451d7a56140828ef922d600da04ac01f1b8e026404a41a3812a100c20083f71dda007c6e380811a8a1fac1898ef101330f942178eee812b007c6e384371de5007e20080810a5600a41fb8eed003e3bcc21585711ddd007e5ea94750102100c6a28095006e007c52d4095a1222f54a3a8ef9005202042018d450396508c9bb80950126059c76c90bf07ce12048978ef08103020404c8fb301ae3ffc11381a30102029c04c8fb301ae09b410d41a381323ecc06b8fff01ea068c01b84031b0e02041fb8fe907ca12b47fa41a3806e020405381a2810300a470382010ae2381c04c8fb3018200dc7f0826d1dea))))) (q (q (q (ReplayFast.packedGroup 6 0x194403d81190dce02a40558637225e21ac06d837f015a1f544cd40db898617d40198772815b01cc03d93b2815701cc08e873300d6246c208865100f6497c054c13117920eac09288d880f7014c08e806b02321ccc2088651123617ec03980a901561b9c7c9850f014a30040f98f9302622d141d4841320de0a3c22a807b001e389420e8112815702a408e806b02321ccc48d85fb00e61b7428a80ab18022d1429c933b1be6100c05880db118902ae3998073023a01ac05486dd0a2a137c2648119123617ec0778b4519e2102c2c4819126760cc44e3839913aa24a44e4918d231502a608e873300d61044328891b0bf6014c0398375125a272c4f78213075e050c0548f9309be27c40c1845508ba27ac4ce80c90b9a4d4a054c201091501ae31b86390baa2674029806b06ea17744f5911500e624b405484c901561d8c3fd90f70816085c1ee80c3023a03ac25f84d313e102ae029818906e901ae0298073015213240558f9300d618e431b85dd0186047439986e7014a0dfc88a85d5133a255c387872f07861f243d380ad07620edc1f0903b238608fc141850f03e607d49fd832d06e204ec1cc40ad8152132431c86370186047439986e706fe17544ce911512ae031c20b86390c6e1774061811d0e6602a426486e706fe17544ce805300e624cc22f843727a502ae31c86370bba030c08e873301521324373837f00a644542ea899d12ae172c38780730c62077c05580ad28d20ec40638437232102b61bf84c922f2432c3e8857510023b44056847d05260eda056c32f22f21f243d387d10ed21f343d790cb018e464440e884f034204a418640ab8c6e18e42ea899d133602a42648053222a255c2ee80c300e60dd49de89eb0ed643dc21f840b07ba03aca5840a980a618dc31c91150baa26744ab8175037a02a44cd8b09052102a60de817500a618dc31c91150baa26744ab85dd01520dd44f58213018e02ac072877b0ec606040c187fb13be27c487b84df188102ae02980a906ea02c40de40a9837a05d431b8639222a17544ce89570bba01cc397821522f21f443e4877d0f4e02a41db91c3050602ac05380ad0262110401b81ab105e02940be93fb06e102b60618f9301de1b7426f87c519e102ae10a81af035a242c1f0817d06e23e4c36e911e815306f40ba86370c7217544ce8053222a255c10585dd0b9618c44c591790f921e9c87d884f018e08543e8877d024620043b487d30e5e4f5c9e9887121ee10fc865859d015a02a409f80ab03de192434882d1020a186a0dec17500a618dc31c85d5133a177403983b1125a24cc22f821f0e5e0f0c9e987d1100210bc87b417580a601cc0ba8515125905d631b86390baa0e340e9411d8d36014c03993b500a601cc12981df02ea1ef43e487c30efa1a6434d86c5023a00dc098933d22a606748b983bd0662275a0cec9f313e22514496411d80a601cc12981df02ea1ef43e487c310561a6408e899d133645dc1ba93bd22d90476029897f023a014c03986c50d3605d43de87c904a6067409086c306a245cc49e915d0379067661a91730339094e0ba87bd0f921a6c36286c300a601cc7c9845d00d606744ce838122ed05d631c90d70d2e1a6434d86c50d861a2c02980730e6605d41c18f93026206741c08037084a10ec1b182c7089a143c0fa8253261d014e160805282eb1a6c362807305be05d40cec131033905d603982df02621a8c282863921ae1a6434d86c50d161c1c3988381064e0cbc1e087d11056114c2cc81751219114e03993f317910c9e0988037084a0d8c21d8327089b4dc4478442591f204944954327858e094c19342df8d321a6c3458073084a0d4416f4425aafe277c4f8843b217646944e5438393e628c44f28383127a482c85d89d7058e454c0988175121d0d461dd80730d863e4c0ef86990d361a2c1978351084a26744cd93a10fa21f2441587bd0776077c1c0872d0a121cb4226843b13aa133c494444d92561ad44f1443b891e482c49d44258d360d445e8832f0d863e4c34c86c500e618c41dd811d084a275c51889e5070624f4164847f20151096197869900e633e443142df8e0e0b7a0fbc1f709e9106628a898487d74c546ab4189842606221b5c5e9098d0bfe03c84a6831700440c542f980f2339a170c2e121990bb62778da485c34bfc02842c381864ec205dc67301750a7e1b589fc850f182c22d425789961132127d53508e5085e4ab919d13d50846306829e8407442438941fd842e084c1f741df88761a8c108848883a7014c4bf41d1884a14e20cad49527b6425a050c257014218420b8c7730c050466101811881b33f5427c40c38406014630385c50232181c06b82ed0186449c0ca86d501b23e6c5a2805081b3181c9498cdf09fe118415f82c5050e036491183e9151901460288607018613fc08c80d72526337c8938195136e2e6423081d1057e081c0e9817110be38ac8328df905fe4c246dc417181ae4baca28917b0bde21bc0fe81ff0a6605c422941d3aab641da028c60701ae030c27f8b99057e01441628f9b040e035c08c860703a2030c27f82bf173201441628f9b2b3e07fc85b8b4504e24ecc83241198c0e151c973800701ae171460f952f08c217042b1824f0db6139417c949708ea046425f82c310462b3c0ef805303a50b0e9d98e21182a37320adc15b067a) (ReplayFast.packedGroup 6 0x236c1f593490f1a1e846229291019e0d744c8897d024a0ecc431412592fa25cc1c29486822b235c06788ce81e3182c3038fd722ba3c7c17e903922d60bec759406d88ae049c07980f1168a01b42de915481e3013c305860701da115c11f80f1092a07b48b58e4709aa48c421782bd0772033c1db40f1824e15e2027c04f012702f4036404f8c0e182c31d922f024e0e2c3058409009e0452043c49509820f84250849d06ee1644173406da2ba182c0938607081210f407a81e51fae0bf41b3903880bb029c8ae860b003602042048607087a079418080ed087a0304036405b813a016a027c44300ba42341fd915706c20f4a015c4011b8a30546fa4027804e09f401d40278192049476d803b1f821d2c0618fc301e2009c7dd804f1bea04ec1318f3301260eac043802b053a05ba049c7f11f95021e7e0813b0b361d2c1d58a4d0f1a1e843c5860f168a049c16290a10452024c04b8f59220e0d74543404f82ea009e07880c9007604940bf8f5901863f0c2ce80871bea3b6c3a58fc107fa3ee42ac802704c61aac799878d009e07ec3d0906b09b209243078e2901fe0c3c96a417f8192049476d803b010e37d4013874b1f822a2c25c8f33053a156c0b7c1dd009e05fa078c0c9007604940b780f083030bbc1d5416f810e37d40b7878d20d63f0409d8f6301863f0c76d82ef075602fc7de86190d663d6454584b91e660a748ff817f87fa3ee20b7c0c302de3f0a078c0c91ec600ec0928edb0e963eec0ba8df506163d640bf823b00560eac17480f11f5105fe3c680c91f8200ec09280c31f8604ec2cd8edb0e961e843c582d1220d05d606480c320a505be9a48eda8287291457b413b8ab6098c799412584de00ea091c30707550326201803b807635cc06484751af9032601d8d730192104c6a140c9807635cc0648d13007a41bc0648d13047235fc181808306960f6a064c1231af614dc01d8d7326921e3c3a680c920de35fc332913707ee35d2064c0c9086e35e2064c1231af6049401d8d7300820eac9a4878f0e9a14dc064803b1ae6153436e83f72a1635d489b8661139a051a092c03b1ae601041d583010105048e01d84011ae503261838d7e807700ec0618d7c80770f546b9803b086a344a01dcd73007610c46bc403b9ae6109ca9084631aee020c1d58ae900760c046a140558182056409180c9024a050c02a827b01860eb4282863b027609b4682816f04c23d120b7c66520a101560a180c301820494091815904f601546828c892026098460a8f448287030c06081250192048c0ac842f086a050c80283fb0c7614ac0b783ad00aa3414809826128d905be06183fb0c7614140ac86650956205c40a8797107a31d453b8d0504b651b20a1c12502de0f74ab841258246032403180ef024a10bc8b5815924fa45bc20980f50a52050c0ba866502fe0fdc782417fa3ba02c44a0417587ee40720a1c0f5085e00740ac880d17b63c4a092c0410192048c03180c302b249f4209814302ea40ac04683f72042012c00e812482eb00740618159101a18a41fb8f0905e23e3a0a1c04122d60074817808d07ee40940258125a18603fc09a40c982460494064927d018603048b58e3102b203b41368dd5004220341fb8e18819309b413d80c1024a030c70981230a0a056431d80c9075a04ee33293c513da12aa064c0c302de030409284091a0a115408d823101920d64881863f009a33c455783f5249e423482f82e91bdd049609180c10186049413d8143075a01546828c15027501560b7823100c600fc2a78055169e0d6432081ff009a1954113413b81860304092812304f60564682863b0a5604ea0a1c0c304f618ec28281590cca12ac40b88150f2e1f7441e93c514ee377c12d8c751a0904ee80982611bbd049693e83f701ea048c8b580c10826049470d8dcb0c520bc46f44125882614ac0928bdb1bad049620985190bc218a46f582f11b9d048e060816f0186302c8b581231a4a348c1fb84011a324b0c28c85e11a39048e06180c102de302c077916b00c6048c176927d2586199426a412382de030c0608c0b22d610bc6cd927d07ee104c9618d951a9219942ac80272379047607a80ed081a10b4815411995a62aaca2f820e8227014c34241058b0a193c34340eb818e06040bf81ee81cb030c03993f10b06530206dc00f053d032611881bb020102b629382d50cb502ae6e98dd71b4e343c6408dc08153014c47393c325fe125203dc3ad1a0a0c1c6de407580a6067a039c05300e6035c801858d14f901ce02980c30b8d01ae05293f680a701d403d811d0e6601ac20880530ca2193c243891b0bf618dc03985a7040203bc054912f10d6112c042914318bd02a692f820080eb01ec31c811d0e6601ac208805302321944327891b0bf618dc03986e706fe01d4100925f04020484897886b01b602a49de8331154502a6054833113ae27546b289288153077c1ba892d139627bc4f989f1033a0ebc0a181830eee1de413a8827019245b44f58457133901d6029811d00d6046439986e7014a0dfc039807b03be18e420893f90ca2193c243891b0bf618dc31880a901560484897886b01b602b44f8819d06ea24b49de89cb13de27cc0c1900b0eee1de4623814313be09d4413807527f6031c8b68085237e0b6414689b8815b18e408e806b12361ccc208864f00e6)) (q (ReplayFast.packedGroup 6 0x67ea8180ce833b4bfc2bc9127137506461788f64831f0a7406d418987fe006ca314003800608b20c2c00308cd060e001847a80b3000c02c417f80060a8a08bc003022d05e6001850a82eb000c4ce416f800633da0abc0030569050e00183ec827b000c157413b800612c2093c003095d01860018060824b000c254411d8006123208ac0030905042e0018b60820f000c20c41058006119207fc00308b103d6001854481e7000c47a40f18006184a075c0031221036e00182c4815f000c367805301ca18d4075800701b6137c286858925fe050415b80f101e603d449183ed04f2101431e81310c824d6c05884430a5202bc68640f581b6137c22a90e281e709b4078c00301ca03ac06d84df0282162415b86dd21fa0b1206dc00301e603c415f84470886001c07580e506da1b7402980db058a446c15b912d168603d4140808500fa01dc11b8c1a81eb0c6c5048a6281b703d400182bf000e1b3c02991ef009a036c13c904681eb000c36e912b03ea1b3c51a9415057e110c02984e9096a3e12079c003057e001c1378413208d03c607286cf0c6a2b4c28e80530c8103ae00186cf0dba03c417084b501d60afc223844300a603943618a8b01e6099c97940f38006123425784851f2e2daa078c0eb00a647bc56986dd031e13a417c92f281d7014c8f784df08aa106a072c003088a03943e240db8a9a41bc0ed80da81cf31dc09840e589be0afa070c003133a284c0fc85e50745031e06382190511037e28a8923130e0e1c1c98979139e26c206ec00312462674a3384c0819f000c15f40cd82a20c9205ec2e9008502be6d38dbb17b636ca054c24d0a263c8a04ec05315fd024e0779102810f0dfc0434091a20647bc2ec408fa4e6020a046c013002e027418f820e80ff3dec84640578552314a027c05301c9000e160897f04be117422b82bd0c1a0b043058003009e01fc19780f3047e015c046822500f20652046c2231246023c1dc83b720761ea4046408f9246088c0468767092a2df202bc4f30be2041402b959880ff430443187d10ed201fc86087d11002218c1dc83b701261b9203fc4c916fa029c0c28494809f000c22e825f08ae26441f7804f011e1f443b481891246019e0e485bd132d013e22e82bd12b20fbc22b899104be0b0419780f3047e40ec3d587690312248c0e481790671000e22e822308ae0af4001892300ce26441f7895911be013c3e7807f011f088c1e28cb5077a1c944d5837f00e626b2027c5e908ba457402786070ece1ffc8ef8871248a46742178429019a3c040af808f1c89019e001892304be115c15e80910f521ffc03383b9076e40ec11f80f3065e024e922840b09660bac91486050745019e048876708ae0af40338b7c81231cc4001892308ba088c41487cf0a1243041d9833d2805019e398845d0446097c22b82bd0582182c057806701220cbc079823f012610bc2168509104a1e9c054841520760d0a054c25f065e03cc2f4845722ba013c30386610b2215f48aa883f10821d743cb92e5101e3c22049c25f065e03cc11f8457057a0b043218115066e48e42f5894e81231cc411183c510c618143e8842d1002024405492f281232574922899480cf000c491845d0446115c15e82c110361d9c41487cf0a5e43041d980dc800711741118457057a024c05e8003011a1d9c0588b7c8007066c4c889590982237c2e9818900ce1d8c3d387fb2076470c922919d027a167c04880eb000502f60cd845d0446115c15e881b0ece1f3c62d808d057a115c40d87630f4e17a45a2825f08ba4574027860b0c0e26444ac84c101ce40ec5b28d23081e210c60c408d90520232049c3ef07c21bcc8cd84a106fe0e8c0398376811b1cc49ae406d874e249c041405d840e247c6da405ba64a0d94316839e8033000400c404f80da016c02780bd08060172036c05b0c16013c13c847680b7182c303805b01da38443058c1522ba374a02dc08d08ae013c305860700b6421407a806c80b7016c21b845d009e0cbc16094e280b70234027860b0c0e3d7c02d806d854218ec08e826d08ba0fdc810806d1d66023e8b5807925e63e249e1406d8c0e182c03684ad20de0b3c818405b811a013c305860708ba016c917840307ee09b42df90211e3e098430685fd1e9a023c5e38156811f45ac07b86ab0f1a1d2457b90b320621204564405b811a1014045804f04f202bc305860708ae023c264840b009e368407080df04c209b415e82111e9a016c1ea83f707ca10e481090310ff2050c083857f04fe042a02dcda1033640542048c8900b603a46188abd1f390236027808d04f2024a046c04f0c16181c07a82a1205618ec716826d07ee023424a801d1e3e408432380ff009621944e083b501ee1204954903081270af422b90851246102c22e860b0c0e17a404983bb019e38b469080ed1bc238442ce80230b761aa41c883a70101033e49181fd016213041dc83b70e62135c90692448127115c842892308ba024c16084508127182c3038e2d1a4203b46f08e110b3a008c30586071c5a115c02785e904da0b046e9837512fa260c8d68790810f01cc493406d8c0e182c78f83072071013e027845d0c16181c04980ed019e01b404340cf809e182c303809301da01b422b845d01e2457430580f5210a0b0409380f3047e0af4067916b2065033e2178115086e) (q (ReplayFast.packedGroup 6 0x572013c065004e0bd41718f6e83a708e44de41d185ea08f20e5c2390ec23a920e4cf9d18f23a820c2c185006d05360a683011b1905360a68036830b0bbc7924153877a49b40c2411f8572042a082c105081102d61e38cff094a0a2c154861d0f3e02d432f816702a6011408f41c5814a1b442a681c327f6129414681da838707cc0ff8b67221506b608580da814710144bf80a31315042e46c810b035a2c72085c10b045e265a085c8d9046a0d4c1178b4b010a43f40f68035021601842bd8f728217070c1a990fd010a1aec2258b4b08aa018c004858f0b0e0e9411a8743021642e20e1c35321fa03a422580351696018c5a28743046a488425c893907360b0a0dec15f00a906b62cb85f1104602140d682968377059429641b79e0206ec78f41b181ee08ea048c0d7012106a656e9566830f002431f41838ede17fa0b9c31d27d505be1768d3d060e353207cc24d01f105ae00083f4812b06fc04a415daa66150c764414180fe276208dcba7038900c601882550d1102a60548ee702463f6a08bcacf0eaa1d7c8358841234e568418783111642010a076c685192a1882074c00900b218fa072c51b0a42159c2b5856f03e20f7a065d0bd026102de03f91ae815f070ca6440978886033a046c0c11a9618243359377298a3e6c04681110c7e4122046c6090d6101fe03f8395168901fe5a2818d00fe0d1c15c83d126be1c6457688350f8d01fe5a2818d201a1bf41bd87b3168a063480686fd06f6025c17f82b917ba149425c86ff21fa319c114807f039606c48c08001295901fe5a282b9031a403437e837b17ba319c03f8aa5180501fe0048739072e1a6c02881b70dc501ee0cd835300b2002431f83e280eb444400390ae80bf0fa47cb405d810a15e202ac02d007501368e685b1050100260048bb5009a002403a84df08aa01540a0933f02cd013600480750a1a1cdc02e86c322d6013422580850412436c003822680bb002403a850d25fe017c20184130802010422a805d10a60ab4234405d80ba017e004807509be143497f868102621154042842b083a4e8c01f82c280bb002497f84030d0225ea026cbb50011004e968804916910026026805d00120eac00994950402014c91f401380ea004c13e800925fe43f446c9521040e383a02ed2ff00124d6a026c27b0027002497f84550026044c02690fd03a2017c01b805d23c1017e00492ff21fa074422a807509be017c8f083ab06be0d0c1c681a91401017e00492ff21fa074422a807509be017c1d5835f068606a419f834111f9017e97f90fd03a2115402ecb9f067e05bc016803b0bca057c483404d8026044c00492ff090a004c03a86dd08aa143439b8035072e0b9415c813a8027017497f80090026030c0578b4501864d6c6de401380ba013422a800900ea137c28684c90e6e4bfc36586dd0036017c0728277267e421420e8141001e004c046837302d6197403f405f81860eb46de863b0cca478202ec05d078e0fdc026845500120d6c5f3832f000501761fb804d08aa002406192ff015e017c1ad8be70826100c0618b4526b6017419d405f80ea104c20180090186137c286873725fe2d1415c811726b60cec02e849120061534065405d889e12545b280ed1b662f6c686404d80ea01cc00d84df0e6e143422a80090a924bfc9ad805c8013021403a80b7080214340b98009009a263422a80e902ee006c03d903d2486137c8c384790e6e0dcc36e81590a0a017a05bc0750a1a05cc004804d131a1154074957102ed0136026826f00f709b40bb404d809a01d407280090dba5484061807a809b100c0bb804d0285017e8c18bbf1772203403783f916463c5a026c2ab00ea143420181732486178c2ef814909be461c23c800902ee006c19780e50e1e1b74365837f09924bfcabd83d90a4e18bc59c8397124613444bf85f90809002603a84df0a1a1324039804d080605dc8c381732216052422a800900be44b403fc17512ca262c4cf8975030e2662004c0750a1a104c004404d80e601fc042804c80ff030c057807f0e6e4bfc25d83c9016e336438a8ab4815f01d405780e5200609da03fc07300ea030c97f8b4504de01fc026c07522161434921804d12a2089a03fd003079209dc05b400981861cdc0044075818606f403a86e90e6e1b9c34a91cf00e601342a8854d25fe0ae415d8b45246d01d6061807504c201fc02981dc81230f1c271407f80ea0f1c97f8075168a1cdc89d8455065e0d6c28781f501221b8434d807f0005024648e80a50b6e0cb4987870f0a9a046c20d9085083e024464380170305051e38782ab26d101d639b913b00ea051c57e9494828f051c97f8b4507521004201815c828f01d439b913b08aa07240ee814703a62bf447741478e6e44ec2a683f715fa032c477814683bb1cdc370869b25fe2bf41ce41d3a3de3f2c86983a88393092c0decafd01b506ee24d8ebe80bf081402f402d837a019401381bb075600b413780c31dce14d41eb87d70fb21d243a6808504c609f475d8ee50ab6445c3308be507fa3b748598481028d052e1ea814b054e10c44098ee2837709bc0328027037606f421a8dc50862118c77141bd80ca305401341bb810a00cc032802704de030c77392350fae1d2413192571e6a3f4457b83fd1f8d05ae0b5837c835f2a1474b41ada50e01820d0c07920d1) (ReplayFast.packedGroup 6 0xc3c05f8d3b019a0c1c5ef8f4e819b36ec72a82430d5502fe056826101b60a74015830f001a02fc0128239207a100406b80f703621e343ca878f0e9241ac3ae874d07ee038c29f82451aa902fe056826101b60a74015830f017d031600489ba817f0c1c0128239207a035c006840103621e343c787a120d61d3405f80d9188a1994062878915823922015c025047240f4006840101ae03cc0d8878d0f2a1e843ae802b01c20c1c6dd8eb3188a397a015c025047240f406b840101ee06c43c7874d0f2a1d743c6906b0e921e84066811507ee038cac48c4500550456012823902de4b447a840cd8f1e1d343c6906b0f42035c0128239060e03640668c4525a65622079c3651701038e0948d6f1e9103861fc8025047234ec52a8f4e818b10040128239207a06c43c68749060e0fdc0628ea91caa2bdc74e40d9860e504472b40cd9c9204a401540cb82ea16e407040bf804a08e405f9588818b1e248de85591ca502fe8d38da8815f075c60140ad801a075c07c40a980124bca017c159035900ae0128d5b060e34aa00bc1eb0105005601c809e801b0054003800d04f600ba00ac0af002a098401582b9001a005c82f8c15008e0c040564017802e02bc00a80d704c200ac15c800d0152481c32280790a4a18ac90a816706de0adc1e48c15017d005e057801504c200ac15c800d002e417c60a8047060602ca00bc00d002a00ac15c80af06b608e406b8c8904c200940e780a904762f4482e88ff0cf219cc3c6835d002e13b43d0811523724bf42118c1511b202b40af8d58817f249c02340af802a098401582b9069e0d340068c15008e0c0c05992f3001231ac49340158056003401282390502092c00a905f005d02a660a81d2814f485c039931a805700ac06b823904f632241308957058e009405380a9060602bc85a905f0182307411d8c150f1a385480790171b263d1c8358789234e404c5fb80490112031a05bc34d026102ce01290171b2604a47a340a9814e00ac13d8261001a020406d834720be00940418c151fca3ce433280b2814f00ac13d8025014e036c1e78353016e0c7482e80a9299102de00680250106333401b40ad804a02b2057c0a7005502b67288e97025234ca053c34701b5011e012812a805700ac00680250472036c51a8c6704523e6c37e8015005e088499e905f154a0c8490a8500805f3054053402b808e0034056905f005e0994015402f815a08e401285108057029c0178239018605ec012823b0f2a02bc17a830300763cdc7ed9013086a05649bb802a815f1f7c3ae8083278a3cfc3ba8fb6815b011c01280cb01b5029e8538e691fc9011e006801583a20eac1808c151f51003e43092f2801b005408880470cb20304061802504f609840568645240e42d49c0852306ca029ca81809f001a003c05781cd227102be098910f286502b600a804704f6098401283c7065e10241ee80ad0136540c0518174815b0054012804704f610241a68319013e04c4219846e814f05e4023c015008e029c132809f001e02bc05682b9016e481c2c0813102b2042a05bc015004a486485e916715fa26ea056c015013e003c0578025069630740538265000e011c05680db01b20a74061823902f6425c11d81750f1a028c60a906b23fe3cca057c36529d60a62056c0a70b1e161c1329219000e15d402380c301b603640ba836b015e0da416a80ad222a4e7c2d980c5081609a44c540af804a0e7c0ce839c814f011c10680150472009414091570812055404f80a7079a0ae428b90bd08660c8412e8130814f00541a580470186029c84b9545175e4e5a053c239004a049c14040478b2e0054012823905021a1482f8861024d005602380a50c7e029c023827b0c4600941a7905d2312529400a89551235029e02380250472001c053828100ae0ae405b8861041902a6ab68506814f011c052863f0472011c0128221000e2d6c05381a51ee5029e00380250472388c82380ce80ef00947088d170252377a02bc239004a088405283a7024a049c0574047808e006c02b4065953a047202bcc1500ad011e60a8047078e09ec03281af04c204a47a383071ca101960128d33060e364a02bc239049a048c76740478472093406183ab01520c1caa1829a806715840298b6c80630c1c5d2402584f20092013c23902990096042806500aa00940e882f505fa09f401393770c5a00cc31f806500aa00940e88027011a036c13e8263192a00c2019c0c3224e335c07882ec804f019402a802503a20bd413e826308060b8c17e8033008e04bc01340338806030c0328e0b05da10d47f24027804e10d46f240258806021402b8033004a019402a826300ee04bc5d380e900ca015410e833480ef23bc04f8a6b0199015e042806500aa0934003802505f60b8c13180570572042c1a0820d03963994725802f0f11015e0328055292a00960428597004a02fc0198c95022601d4032805504c6459c03b8b3300ae218415c895702160ccc17a817512d225bc2e790f880af01dc01980db074e0e7c78e93e916ee015c2814025810a165c64a811300ca015417a826300fa0094053831510c211b2053c0a701b60e9c8d88255247a1374238815b01e6038c3b387cf22ee068a012c5970cc2019402a82fb018608e40128c8904761e3c3a681c91b623a5c8288e50823708e427d811b086a)))) (q (q (ReplayFast.packedGroup 6 0x3940858159243a028425e8328805700c40dd810a800b009c0068239000a00ac024d049000e0122015c027000a015c061802b001a009411c80db011201dc00382212402049c03c9097272d022600680250cd60c240b84057801a08e41728007039500160158027001a009411c85750a62015c061807f18ea00843c6829d24021e8404482f505c63a9c7bc80051ea5022611c808905d21db2044c00d047203f47b18f6b086a10c46f184631ecd01fe012808305ea00ea010c23900420ba4171876c8043008411c80250aea0a0463a878d0e921e543ae85310f1e1d346b787930f76255c006807f05ea19b40b294131ef23dc48ee85ed01f64a1c187834480ff003460a8f6280af08e401380250aea0a04015800d00ae036c093920102e219ac8b38079212e0ea203cc1132222314a03bc00d0235015e0138025006205dc0dd88d8806300c4006802500760bec696404981020bd41748f68808f00345d394a88057009c015800d047203f48b59048805708e4013802508020034015804101b604949008171231e02549fb404398ea1e3c3a687950eba1e343a480210a6200345d38d6f07ee06447e4403185c60602015c239001a009c172802508020a0406d813d2402026c30e861f04d6314a013c00d004a035c13d8261005600c415c83c7004e020c02b82e9018204da013c0d7001a08e40218027181202040608078804f035c01380c1047232240238c15001a3c9c1748f38808f008411d878d20d61e840068c15234e379c17482cb05920b347008fe3027e4a447ee84b91eb5009e0068c15004d010e006916b293e010c5ea89570ab60124298803300420034012823b215a19d48de878d20d620148d3801702be127c17482db018e0224735403184c209ec018804700ee01fc060805680ff003411c807f0182302203fc0d7047232240608021001a009c047804280ef006c023c03104c209ec06b800d004a01dc023808305d204da023c0d7001a011c040807985d237b47c184351f45011e06b800d0252011c6ec82e91bba10d479e4047801a011c1748f2680ef00c4015826104f6035c012807900fe065c13d8261005600c403c807f00ee035c917408f82c648d203bc27b0062035c0128c1d0472322411d87950fbe217413d80d7047200c46448261005601e403f812917b601dc0a782611e82035c7a2842f012e3d0a03fc1cd0dba039a03cc0d7001a009403c807f011e10d4049408f801a00940f34079804a307406b82391912003411d87950eba01e4024812925923e749c64079804a307411d87950fbe0034a4c93c71d4100c6015826104f601e400d802b04f609840188079a2d60034a4f80570252010e0068043060251aa021c00d030900c6015916b005600cc13080d7001a0094018807900fe023c0219349012734341778d1080871e343a48af707ee010a047c00d004a34dc1778d6680ff003401291ca80f300340128d511a5100c6015826104f601e4019807f07ee00c406d82ab0176061c047403181ae003477d809305de057c7cc8f2b020600c2049c025047240f40068e6f1b763aa47598e551d3a022c30c81090a6e21e2047c00d0aba0d6a03fc025047240f4298812925ca1e343ca878f0e921d743a68d6f07ee003472982ef1e5101e601580252216024c0d08061874e036c0e2839c80af0034012808306020ba46964043801a009469a82ef1ac500c60128239207a035c00680490252091c8098efb0eaa13645b2402b84c209ec06b800d004a08e402b802b078e023c55a8081032603042d19051006219942f08c151fc900c6010808101ee00340d8905120261e34332849f100a010c92c8ff6805700ac060800d00362d52015c27b0056098460a80d7001a537c059402b84c209ec015801b018202ba015c05701ae09ec130800d004a08e401580310436023c094819280af003418180bc8063003413d8261005600c4030804122ce015c0df80db00f2529c62982a9171901e61cf802b037e459c020800d03660d6c528806f8dfe1c0478e956480c301048b3826104f6035c04e9149080d015e13d80d7025a0e9c086809d22922462018c0db00820034012816d00f20e9c1ce90e703864fea015c00d0062009411c918317720fe417881291c95003602b800d00560234030806f0056015c03f82b9079e0f441a3825680c300ac02b807f10de023415c800d0802009411c83cb078e0f34a91806116e605dc430928a80df10040e880c9075606ec180808100de0fdc7d5405780ae003405380ac80af0034056802b0802006c02b40ad801a00ac01e8239015a02fc04f8c02817f02b4006802b007a1004130809f015f009418e8083010200dc00b8021060e3cfc0c78012815b0034015803d015a027c07c40ad803600ae056800d047200ac057802b001a035c13081d7004a08e418e80831d9a00dc5859349060e1e5479f875d14a900ae01582b9001a1004012823907960f1c1e6806116e603e485e82510642010408885d1025a2ddc440904b01a604ea015c02b015b188c04d800c814f1534053409b989a014c8e8402b8056003420080ad04c2075c012831d006e020c040830702523cfa015c0ad01ae0034200826101b600ac02081110ba2026c06a8a910e024ce454e84e3073e01e40df8b7106b500ae06d829d015a0984006840101ae03dc01282390056) (q (ReplayFast.packedGroup 6 0x75435f895514c60db200dc3f706cd00660078013018209b400183d1079e0f1c55a82b9068e050412b401384da000c1e3800f00260d5400b849725e5005e02c8c6a8027000c1e3800f092e0f3c12083d10026005c0888659068e06a200bc00f00060f1c1e784970026090415c8355068e16bc2c092f3001204e2009c9d9200e2ad41a382d680070084130800f00060304136832f0036007c2048c89039e008c03980130c622c0c5ff8017019e0fa401282c7003100960cd802b12e20fc40f14017803601cc1c48661018214141158455247a06240dc816b002e188c9cd8d96802f0014240801b04da50947ab4013803601cc060826d039e3224009817f002d008e1978022803f001400d826d007a2f5400f94f521aa2ad400b8173060a4eb40ba85b907ee2824012866100e600c448a4025937600241394021801e018c0334019800a03ac8758a250e5e07a41c791fa800700140018019004a0084001800f04561cf422a923d0e8e152413680051a090096130802100060cbc136802386b60c3c01195a9019d008e00484550196008a010c0050006003c0318019819e09b48238d0480070fdc00c826d001e000c0108025008217848b58a6b22de04cca53851d021a00a40e09167023201cc96c4029800a02745ec83f308423c6c6e8842f1e190096010800f0032000c012946100e200cc1028bc726720f940824025865e266c01284c910c643aa012c99b03b202741bf90eb29222892010c005001e0064001826d001248f422a802100824c7c8b59167036a529c00f837912e10086197826d001208ac91e84e10e7a152400280690676032c6a68f1101fe057c996400386b643944dd835b21ca0cbc22a80028033003c07785bd0289004e002808100260ac200bc00506463c8a007cb45001e0ae4085835306aa09b400b80090262009424a8028802f003c1e382b906aa0d4c0858131002e248c03d84f71245003e00780c1001e0084021801902620d3482f80368033003c0988005001e010c004853d00420114017826d04c205640b48019096e3412022c021001e011402186e9016e417a021c00f008604c2022c00f0262001401784090042003c136826102b20d6402186e90d0247bc00c80d1289e45c4682401984da453c00c404382b200841368261008900be0078041013e09b4010800f0262001400f816d005e2d9c0ff912d276900be0028927003d008600783a700120084088865903ae1024017898d0892033a017c0a5264a002429e8a9d0262044432c834d2a9242d4291910f02ad008600780210261008e00281b71a990086011800f074e00240ef837f02420cbc1ac8021099200bc0be817512460dac0d5877f0ef2260c3e580f4805f059cab6802f03ed008600283a700120dfc007812104da0cbc01080430c620c343d887af10561f340a98047277a03746e8404783320e72021c02119fe07fc03283a68043008c1d38009001e00840b3402f85524fda011c3a7001e0104004853d026a162c01182a901b5008e007810f281d003e5a2800e8033036c9da80428027020c1598ebc801f0064023800900e64bcc023800903be0064039802f002610241ee826d04c20564821910b01b60a7400785150bae041c9da8885040644b41558623216a008c26486cf21ea2a34412805f0ff60dd421f89ea80473c0c9d98022808f00641368261124e005c022c0db124e010e14e800e805f09b400c8261005e009c493800900e6400c02192f2806f00dc3744043956a410c85a910f062e02c451740198036004c204826100320e9c02980a500860d6c2db80530189010e36286d104120294029826d2086010c06d80b50739010e885806a80470014119401984da004c022840904c20e9c0118037073a036c004853b009e2a748a4809106b63c74a79806f05a60062011c3a7004600de26480091385008e13682610046036a010d56d019d004e00280210066004c1368037003e021c28a892706b6002484684eb110900de010801304c2036c1d3839d00a61b1436880a506b6051c54c4021800a004c1368261006e007c18280db0a2a0a7401088d4806f2d14130826d005e0e9c004837f065e00dc26484510faa130201bc013074e002404e8ae306b500c6002815f1c820f9c71e402f800a02aa009c00504da274c88580130a9a018400f8183276a485c89640138286001413689d320860984009801f156a145449390b50012400c88780df1302260a009c005168a40f414e8159005e4c94009402f874e00240cf4023800a0a748c3815901220e74380811d1e3a4c9405c80139772460c0098e331d720bcc760400f800a0ac40418023001d008600284db02be0084719879907f100960028024805700141588081010600dc14a8c30804f00141588ef7086a371a012c2a51b4d008600284db02be0efa007c0050102020c0098ebc801b48044ab4005801a08e4013800f0092009c00780570186001404682b9004a08e41e5802100ee001c0448220804300141e58027001e015c15c800d004a08e420082810062011a007c0050572009c0068025047215d4140802b21fa03f403f8051004200bc007921d27864a1c0c5402b8472009c01285750502001415c83cb0086030c015808d00ee022607480e5001e1654050400fa17a003a021c3cb001a009411c802b0062010c12740318a9a) (ReplayFast.packedGroup 5 0x1aec2c78597000a425c0a487db0656008c143400180a2004c00a80850002112c02e81ed001a09642098acf1a96208c00c900318de2c8489693b5212e4cea00ccd4b0826249c0368081267600dc01d81171d550036009801500ba112c0008085031e0a0400681270032425c00e8927223e4ed200cc015002601740008087168a009a00ac017003209c41328597000e10040c79495002900660618019003e000405494950826030c979845511b2003c8df8d4b0a3a00845e7841b25e10086a4a80c3124e4cea00fc0190826096413780c30d0a4ca456780010226030c00f800f11aa4cec1c788e4803f044c342804d0401006600c80c30002063ca4a802d003a0a040068127003e061c979401f81860bdc01590492ace037a00cc0c3031e1a140898c9500ea000400c8201005a0074006856d124d00660c78127239a4a341108623005e01f40a8401580aa007c00a80210031006e0bf801a80434f143eb906b23fe0fec010403d8d7608c42c5401781ae004e13d8002800b006c002801e8023020c00980110946005a01dcfe30132380201bcf3d1e7210d46ee4033853a042a002c005029500c614e80a0805f0b744ab402b800a2f92014c29d2389009600288da80470a344ab4021800a3b7200fc0051db500760028ed8803700147734019800a3aea00bc0051d7900560028ee88027001477c4011800a0ac2000c003000200b406d808504c601f40088113192a0e7c78e84dd040100460008085000652540164001802200040018113002a525412c8177237e147c009805b229a425a00ac003000200240088113082610241ee8175132e0fa405140138d7605dc06d8171056e0e84322401180060004008811301510046001828101b6092c0008113212e48040ac817702e20054002803b1dce3b0c6e2801d011610d476d83f70082178476e809f1dc2012c7628109218500060098259074e036c20980030af210240008685159e44649948011002e236493d8708802f3254342807927ce4172000c003074e15e497980130826102400183a70af20e7c0c6825901b608ac0008019007e46fc00b851b05520a2c40c8226803323640ca800e802f0e9c01f91bf039a147c91d86fd0e02124c62940138006036c140829d2402092c002839f06ba04941d3837f0af2004c0b0868500f213f482f90b5038e08ac46d88b511be235447284cd11b9004e00288ef00763b947738ec30a56167414287a50f461fac3ef874d00263b6caa083d68027001477283f71dba44dc1898be500663b82007c1bd0755000e13c800f00060f1c1e780130182006400b801b003e0d54979401f8b7a0d241ab910b0202))) (q (ReplayFast.packedGroup 3 0x12744d24003800200340008051000e165c001873f129a53144918b1d03c200cc2e4887f00ea449c4308029159e001414040078002001c006c1e100660564979400780020f1c0038271079a1aa40764007800e0564005c11f0001001e00083c70b2e0f344a6807510c2002c00083c7079607840198005050200c40124005805a0ccc4b5849d12cd000600a800100c6002449383a7000a09ec138800704fa0994008801c800b0054000806300120e9c0618013000a05dc00682590031003600a800100c6002449383a70186004c0028177004e00e401e4005810a0052000c051002a063c009800108024f2c13e826502ee) (q (ReplayFast.packedGroup 2 0x21b4426924d03c1001e0008009074601641bb8633099205d42dc86bc800b00040018afd21fa0164004800b02b200144d8834122ce003a002c0010006002400580c3006a05d4390801b00020864001845500b200240ba834101e2264c0b281a680070004006800103c200cc02880130006165c18a8113135a) (ReplayFast.packedGroup 0 0x5c0008003001205d487e837f15fa00141d18721000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34611 : (runProg 6 (evenMask 217) (s34611,get4 s34611 0) p34611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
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
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u26 := (R (R (R (R (R Z5333 u22 22) u42 42) u86 86) u90 90) u106 106)
  have u100 := (R (R (R (R (R Z5375 u22 22) u36 36) u42 42) u86 86) u106 106)
  have u38 := (R (R (R (R (R Z5383 u22 22) u42 42) u86 86) u102 102) u106 106)
  have good : Claims4 f s34611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,Z7731,(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z5745,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6404,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u88 Z2898 88),Z6982,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u100 Z185 100),Z4740,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1020 84),Z5978,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2189,Z6532,Z2189,Z2189⟩,⟨Z3119,Z7116,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z414 1),Z5009,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1305 26),Z6087,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6706,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z7255,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5367 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1501 26),Z6196,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2678,Z6829,Z2678,Z2678⟩,⟨Z3460,Z7593,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,Z7794,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z5833,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6437,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2946 113),Z7014,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4797 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,Z5999,Z1142,Z1142⟩,⟨(R u44 Z2261 44),Z6566,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3164 127),Z7148,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R (R Z5077 u22 22) u86 86),Z459,Z459⟩,⟨Z1381,Z6108,Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z6728,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7291,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),Z689,Z689⟩,⟨(R Z1549 u90 90),Z6226,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2727 113),Z6881,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,Z7629,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R (R Z5852 u42 42) u106 106),Z934,Z934⟩,⟨Z2003,Z6462,Z2003,Z2003⟩,⟨(R (R Z3015 u90 90) u106 106),Z7047,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4894,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6028,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2343,Z6599,Z2343,Z2343⟩,⟨Z3208,Z7187,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5176 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1410 26),Z6135,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2569 113),Z6751,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z7353,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,Z5495,Z710,Z710⟩,⟨Z1629,Z6258,Z1629,Z1629⟩,⟨(R Z2801 u86 86),Z6901,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3593,Z7649,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5890,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6494,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3071,Z7095,Z3071,Z3071⟩⟩,⟨⟨Z364,(R (R Z4949 u22 22) u86 86),Z364,Z364⟩,⟨(R u26 Z1289 26),Z6056,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2378,Z6663,Z2378,Z2378⟩,⟨Z3224,Z7232,Z3224,Z3224⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5341 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1467,Z6164,Z1467,Z1467⟩,⟨(R u113 Z2621 113),Z6808,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z7567,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),Z5683,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6310,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u127 Z2849 127),Z6943,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,Z7694,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,Z7745,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z5749,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6409,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u88 Z2903 88),Z6990,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z199 1),Z4757,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5983,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2229,Z6538,Z2229,Z2229⟩,⟨(R Z3123 u108 108),Z7120,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z5032,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1310 26),Z6092,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2478 u40 40),Z6711,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z7263,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5372 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1507 26),Z6202,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2684,Z6837,Z2684,Z2684⟩,⟨Z3465,Z7597,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,Z7813,(R u1 Z42 1)⟩,⟨(R u79 Z787 79),(R (R Z5839 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1931 38),Z6442,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2955 113),Z7032,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,(R (R Z4852 u42 42) u106 106),Z249,Z249⟩,⟨(R u88 Z1158 88),Z6008,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6572,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3177,Z7160,Z3177,Z3177⟩⟩,⟨⟨Z486,(R (R Z5120 u42 42) u106 106),Z486,Z486⟩,⟨Z1390,Z6118,Z1390,Z1390⟩,⟨Z2541,Z6732,Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z7323,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R (R Z5412 u22 22) u86 86),Z693,Z693⟩,⟨Z1553,Z6231,Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6885,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,Z7633,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z5857,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 Z2009 104),Z6478,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3030 63),Z7053,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4916,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),Z6034,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨Z3212,Z7217,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z544 79),Z5185,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1426,Z6140,Z1426,Z1426⟩,⟨(R u113 Z2573 113),Z6756,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z7369,Z3318,Z3318⟩⟩,⟨⟨Z714,Z5593,Z714,Z714⟩,⟨Z1645,Z6278,Z1645,Z1645⟩,⟨(R (R Z2805 u86 86) u102 102),Z6907,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3614,Z7659,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1005 84),Z5955,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2095,Z6499,Z2095,Z2095⟩,⟨(R u44 Z3087 44),Z7099,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4962,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1293 26),Z6062,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6670,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3228,Z7237,Z3228,Z3228⟩⟩,⟨⟨Z594,(R (R Z5347 u22 22) u86 86),Z594,Z594⟩,⟨Z1480,Z6172,Z1480,Z1480⟩,⟨(R u113 Z2632 113),Z6814,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7575,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),Z5698,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),Z6315,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2859,Z6962,Z2859,Z2859⟩,⟨Z3647,Z7702,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z7763,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R Z5821 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1875 38),Z6414,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2920 49),Z6998,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4784 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1069,Z5988,Z1069,Z1069⟩,⟨(R Z2236 u108 108),Z6548,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3137 63),Z7127,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5039 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6098,Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z6718,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7270,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5393 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z6211,Z1516,Z1516⟩,⟨(R u100 Z2690 100),Z6846,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3491,Z7604,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,Z7840,(R u65 Z62 65)⟩,⟨(R u79 Z791 79),(R (R Z5843 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1941 38),Z6448,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2965,Z7036,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4876 u42 42) u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1165 88),Z6018,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2302,Z6587,Z2302,Z2302⟩,⟨Z3196,Z7169,Z3196,Z3196⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z5146,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1395 26),Z6123,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2545 49),Z6737,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z7332,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,(R (R Z5417 u22 22) u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6891,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3569,Z7639,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z951 84),Z5864,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2019,Z6483,Z2019,Z2019⟩,⟨(R u127 Z3050 127),Z7058,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4939 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1242 26),Z6039,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u38 Z2356 38),Z6620,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3216,Z7223,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5315 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1430,Z6154,Z1430,Z1430⟩,⟨(R u113 Z2577 113),Z6766,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,Z7397,Z3325,Z3325⟩⟩,⟨⟨Z718,Z5606,Z718,Z718⟩,⟨(R u88 Z1650 88),Z6286,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2820 63),Z6913,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3618,Z7676,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3881,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5960,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6511,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3099,Z7105,Z3099,Z3099⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4984 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1297 26),Z6067,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6692,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z7242,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z612,(R (R Z5352 u22 22) u86 86),Z612,Z612⟩,⟨Z1491,Z6184,Z1491,Z1491⟩,⟨(R u113 Z2636 113),Z6818,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,Z7579,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5733 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z6338,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6970,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3663,Z7710,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3733,Z7768,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z763 15),Z5825,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1913,Z6420,Z1913,Z1913⟩,⟨(R u49 Z2932 49),Z7007,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5994,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2241,Z6559,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7135,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5050,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,Z6103,Z1370,Z1370⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6722,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3262 127),Z7287,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z6220,Z1536,Z1536⟩,⟨Z2700,Z6861,Z2700,Z2700⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z7852,(R u65 Z66 65)⟩,⟨Z864,(R (R Z5847 u42 42) u106 106),Z864,Z864⟩,⟨(R (R u38 Z1945 38) u40 40),Z6455,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z3002,Z7042,Z3002,Z3002⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4885 u42 42) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z6023,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3200,Z7175,Z3200,Z3200⟩⟩,⟨⟨Z512,(R (R Z5172 u42 42) u106 106),Z512,Z512⟩,⟨Z1401,Z6130,Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z6744,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z7343,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z706,Z5461,Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6252,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2767 38),Z6897,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3579,Z7643,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5871,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6488,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3061 127),Z7067,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z4945 u22 22) u42 42) u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6051,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2364,Z6626,Z2364,Z2364⟩,⟨Z3220,Z7227,Z3220,Z3220⟩⟩,⟨⟨Z565,(R (R Z5323 u22 22) u86 86),Z565,Z565⟩,⟨(R u84 Z1440 84),Z6159,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2597 49),Z6783,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z7424,Z3353,Z3353⟩⟩,⟨⟨Z722,(R (R Z5636 u42 42) u106 106),Z722,Z722⟩,⟨(R u100 Z1754 100),Z6292,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2840 127),Z6919,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,Z7686,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3886,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5966,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6524,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3110,Z7109,Z3110,Z3110⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4995 u42 42) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u26 Z1301 26),Z6078,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6700,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z7247,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z5361 u22 22) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1496,Z6190,Z1496,Z1496⟩,⟨(R (R Z2670 u20 20) u36 36),Z6825,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5737 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),Z6346,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u88 Z2889 88),Z6978,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3679,Z7727,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,Z7732,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z5746,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6406,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 Z2899 104),Z6984,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4744 u42 42) u106 106),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1023,Z5979,Z1023,Z1023⟩,⟨(R u44 Z2191 44),Z6534,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3120 u108 108),Z7117,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z5010,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),Z6088,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6707,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7256,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5369 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z6198,Z1503,Z1503⟩,⟨(R u100 Z2681 100),Z6831,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,Z7594,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7795,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z5834,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1923 u97 97),Z6438,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2947 113),Z7015,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z6000,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6567,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u127 Z3165 127),Z7149,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1382,Z6110,Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z6729,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z7292,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,(R (R Z5404 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1550 u86 86),Z6227,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2731 113),Z6882,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,Z7630,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z5853,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u104 Z2004 104),Z6464,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7050,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4910,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6030,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨Z3209,Z7190,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5177 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,Z6136,Z1413,Z1413⟩,⟨(R u113 Z2570 113),Z6752,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),Z7354,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,Z5497,Z711,Z711⟩,⟨(R Z1630 u24 24),Z6260,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6904,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3595,Z7650,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5918,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2076 104),Z6495,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u44 Z3079 44),Z7096,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4950 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1290 26),Z6058,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2384,Z6664,Z2384,Z2384⟩,⟨Z3225,Z7234,Z3225,Z3225⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z5344 u22 22) u86 86),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1470,Z6166,Z1470,Z1470⟩,⟨(R u113 Z2622 113),Z6809,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7568,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5688 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6311,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u127 Z2850 127),Z6959,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,Z7695,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3703,Z7746,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z754 79),(R (R Z5817 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6991,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4761 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,Z5984,Z1063,Z1063⟩,⟨Z2230,Z6539,Z2230,Z2230⟩,⟨Z3124,Z7124,Z3124,Z3124⟩⟩,⟨⟨Z429,(R (R Z5036 u42 42) u106 106),Z429,Z429⟩,⟨(R u26 Z1311 26),Z6094,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u104 Z2494 104),Z6712,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3255 127),Z7264,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6203,Z1510,Z1510⟩,⟨(R u100 Z2687 100),Z6838,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,Z7601,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7815,(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R (R Z5840 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1932 38),Z6443,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2956 113),Z7033,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4855,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 Z1159 88),Z6014,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z6578,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨Z3193,Z7162,Z3193,Z3193⟩⟩,⟨⟨Z496,(R (R Z5131 u42 42) u106 106),Z496,Z496⟩,⟨Z1392,Z6119,Z1392,Z1392⟩,⟨(R u49 Z2542 49),Z6733,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7329,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,(R (R Z5413 u22 22) u86 86),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6232,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6888,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,Z7634,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),Z5859,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2010 104),Z6479,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),Z7055,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4917,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1238 26),Z6035,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u38 Z2350 38),Z6616,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3213,Z7218,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z545 79),Z5188,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1427,Z6146,Z1427,Z1427⟩,⟨(R u113 Z2574 113),Z6761,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3319,Z7374,Z3319,Z3319⟩⟩,⟨⟨Z715,(R (R Z5601 u42 42) u106 106),Z715,Z715⟩,⟨(R u88 Z1646 88),Z6280,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2806,Z6908,Z2806,Z2806⟩,⟨Z3615,Z7663,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3875,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z5956,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2096,Z6500,Z2096,Z2096⟩,⟨(R u44 Z3088 44),Z7101,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u88 Z382 88),Z4964,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1294 26),Z6063,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2397 u106 106),Z6672,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3229,Z7238,Z3229,Z3229⟩⟩,⟨⟨Z602,(R (R Z5348 u22 22) u86 86),Z602,Z602⟩,⟨Z1481,Z6174,Z1481,Z1481⟩,⟨(R u113 Z2633 113),Z6815,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7576,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5725 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),Z6319,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2860,Z6965,Z2860,Z2860⟩,⟨Z3649,Z7703,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,Z7764,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z5822 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z6416,Z1885,Z1885⟩,⟨(R u49 Z2921 49),Z6999,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4786 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5990,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2237 u108 108),Z6555,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z7129,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5040 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z6099,Z1363,Z1363⟩,⟨(R u49 Z2511 49),Z6719,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z7271,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5395 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1519 26),Z6212,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u84 Z2691 84),Z6847,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3493,Z7609,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7842,(R u65 Z63 65)⟩,⟨(R u79 Z792 79),(R (R Z5844 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1942 38),Z6450,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2978 26),Z7037,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z268 u22 22),Z4877,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1167,Z6019,Z1167,Z1167⟩,⟨Z2319,Z6588,Z2319,Z2319⟩,⟨Z3197,Z7170,Z3197,Z3197⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5165 u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1397 26),Z6124,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2546 49),Z6738,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z7333,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z703,Z5435,Z703,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6246,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,Z6892,Z2750,Z2750⟩,⟨Z3572,Z7640,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z952 84),Z5865,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,Z6484,Z2029,Z2029⟩,⟨(R u127 Z3051 127),Z7059,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4940 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z6040,Z1273,Z1273⟩,⟨(R u38 Z2357 38),Z6622,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3217,Z7224,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5316 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1437 84),Z6155,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2593,Z6768,Z2593,Z2593⟩,⟨Z3328,Z7412,Z3328,Z3328⟩⟩,⟨⟨Z719,(R (R Z5632 u42 42) u106 106),Z719,Z719⟩,⟨Z1655,Z6288,Z1655,Z1655⟩,⟨(R u63 Z2826 63),Z6914,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,Z7677,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3882,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1010 84),Z5962,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6512,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨(R u104 Z392 104),Z4987,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1298 26),Z6068,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2401,Z6694,Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z7244,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5355 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1492,Z6186,Z1492,Z1492⟩,⟨Z2645,Z6819,Z2645,Z2645⟩,⟨Z3418,Z7580,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5734 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6339,Z1808,Z1808⟩,⟨(R (R Z2884 u24 24) u40 40),Z6971,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3665,Z7711,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z7773,Z35⟩,⟨(R u15 Z764 15),Z5828,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6426,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2935,Z7008,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4793 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1075 u81 81),Z5995,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2248 44),Z6560,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3154 127),Z7136,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z6104,Z1371,Z1371⟩,⟨(R u113 Z2525 113),Z6723,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z7288,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),Z671,Z671⟩,⟨Z1542,Z6222,Z1542,Z1542⟩,⟨(R u49 Z2706 49),Z6862,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z7622,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R (R Z5848 u42 42) u106 106),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1977,Z6456,Z1977,Z1977⟩,⟨(R Z3012 u106 106),Z7043,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4887 u42 42) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6024,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2330,Z6595,Z2330,Z2330⟩,⟨Z3201,Z7176,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5173 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,Z6131,Z1404,Z1404⟩,⟨(R u49 Z2550 49),Z6745,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z7350,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z707,Z5482,Z707,Z707⟩,⟨Z1606,Z6254,Z1606,Z1606⟩,⟨(R Z2775 u22 22),Z6898,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3585,Z7644,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z998 84),Z5882,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2065 104),Z6490,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3062 127),Z7069,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R (R Z4946 u22 22) u86 86),Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),Z6052,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u38 Z2368 38),Z6627,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3221,Z7228,Z3221,Z3221⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z5325 u22 22) u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1443 u90 90),Z6160,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2598 49),Z6792,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,Z7434,Z3355,Z3355⟩⟩,⟨⟨Z723,(R (R Z5637 u42 42) u106 106),Z723,Z723⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6298,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u127 Z2841 127),Z6920,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3635,Z7687,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4733,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5967,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6526,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3112,Z7110,Z3112,Z3112⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5005 u42 42) u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u26 Z1302 26),Z6079,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6702,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7249,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z5362 u22 22) u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1497,Z6192,Z1497,Z1497⟩,⟨(R (R Z2671 u20 20) u36 36),Z6826,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3455,Z7587,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z746 79),Z5739,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6347,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u88 Z2892 88),Z6979,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3680,Z7728,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3697,Z7733,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z5747,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1860 100),Z6407,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u88 Z2900 88),Z6988,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4747,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5980,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u44 Z2192 44),Z6535,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3121 u108 108),Z7118,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),Z5011,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1307 26),Z6090,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2454,Z6708,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z7257,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5370 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,Z6199,Z1504,Z1504⟩,⟨(R u84 Z2682 84),Z6835,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3463,Z7595,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,Z7796,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z5837,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1929 38),Z6439,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2952 113),Z7026,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,(R (R Z4831 u42 42) u106 106),Z244,Z244⟩,⟨(R Z1154 u24 24),Z6006,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z6568,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u127 Z3166 127),Z7150,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5084 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1388,Z6112,Z1388,Z1388⟩,⟨(R u113 Z2534 113),Z6730,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7321,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,(R (R Z5407 u22 22) u86 86),Z691,Z691⟩,⟨(R (R Z1551 u86 86) u90 90),Z6228,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2732 113),Z6883,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,Z7631,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨(R (R Z939 u17 17) u20 20),Z5854,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u104 Z2006 104),Z6472,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7051,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z300,(R (R Z4914 u42 42) u106 106),Z300,Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6031,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2345,Z6607,Z2345,Z2345⟩,⟨Z3210,Z7215,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z539 79),Z5178,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1419 u20 20),Z6138,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2571 113),Z6753,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3316,Z7360,Z3316,Z3316⟩⟩,⟨⟨Z712,Z5504,Z712,Z712⟩,⟨(R Z1631 u24 24),Z6264,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6905,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3596,Z7651,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5942,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6496,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u44 Z3085 44),Z7097,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4951 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1291 26),Z6059,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2390,Z6667,Z2390,Z2390⟩,⟨Z3226,Z7235,Z3226,Z3226⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1478,Z6168,Z1478,Z1478⟩,⟨(R u113 Z2623 113),Z6810,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,Z7569,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5689 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6312,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u127 Z2852 127),Z6960,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,Z7696,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,Z7747,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z5818 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1873 38),Z6411,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6993,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z201 1),Z4764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,Z5986,Z1064,Z1064⟩,⟨Z2231,Z6540,Z2231,Z2231⟩,⟨(R u63 Z3127 63),Z7125,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5037 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),Z6095,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u104 Z2495 104),Z6713,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3256 127),Z7268,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5391 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),Z6204,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u84 Z2688 84),Z6840,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,Z7602,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7816,(R u1 Z44 1)⟩,⟨(R u79 Z789 79),(R (R Z5841 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1933 38),Z6444,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),Z7034,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,Z4856,Z258,Z258⟩,⟨(R u88 Z1161 88),Z6015,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2295,Z6579,Z2295,Z2295⟩,⟨Z3194,Z7167,Z3194,Z3194⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z5141 u42 42) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1393,Z6120,Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6735,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7330,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R (R Z5414 u22 22) u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6236,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,Z7635,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z949 84),Z5860,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2013 104),Z6480,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3045 127),Z7056,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4919,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1239 26),Z6036,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2351,Z6618,Z2351,Z2351⟩,⟨Z3214,Z7219,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z5192,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1428 84),Z6147,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2575 113),Z6762,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,Z7395,Z3320,Z3320⟩⟩,⟨⟨Z716,Z5604,Z716,Z716⟩,⟨(R u88 Z1647 88),Z6283,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 Z2814 63),Z6909,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z7664,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3877,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5958,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6503,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u44 Z3091 44),Z7103,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 Z383 104),Z4979,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1295 26),Z6064,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2398 u102 102),Z6690,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3232 63),Z7239,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z603,(R (R Z5350 u22 22) u86 86),Z603,Z603⟩,⟨Z1482,Z6176,Z1482,Z1482⟩,⟨(R u113 Z2634 113),Z6816,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3403,Z7577,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z737 15),Z5726,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1798 100),Z6326,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2870,Z6968,Z2870,Z2870⟩,⟨Z3651,Z7708,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,Z7766,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z5823,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1897 u33 33),Z6418,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2926 49),Z7000,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4788 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5991,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2238 u108 108),Z6556,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z7133,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5041 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z6100,Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z6720,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),Z7280,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5396 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1529,Z6218,Z1529,Z1529⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6848,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3495,Z7611,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,Z7849,(R u65 Z64 65)⟩,⟨(R u79 Z794 79),(R (R Z5845 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1943 38),Z6452,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2986 u42 42),Z7040,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z275,(R (R Z4883 u42 42) u106 106),Z275,Z275⟩,⟨Z1171,Z6020,Z1171,Z1171⟩,⟨Z2326,Z6590,Z2326,Z2326⟩,⟨Z3198,Z7171,Z3198,Z3198⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5166,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1398 26),Z6126,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2547 49),Z6739,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),Z7341,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,Z5446,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6248,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,Z6893,Z2753,Z2753⟩,⟨Z3574,Z7641,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z953 84),Z5868,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6486,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3056 127),Z7065,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4941 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z6043,Z1274,Z1274⟩,⟨(R u38 Z2362 38),Z6623,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3218,Z7225,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5319 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1438 84),Z6156,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2594,Z6778,Z2594,Z2594⟩,⟨Z3351,Z7413,Z3351,Z3351⟩⟩,⟨⟨Z720,(R (R Z5633 u42 42) u106 106),Z720,Z720⟩,⟨Z1712,Z6290,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z6915,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,Z7683,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3883,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u84 Z1011 84),Z5963,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2109 u33 33),Z6520,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3106,Z7107,Z3106,Z3106⟩⟩,⟨⟨(R u88 Z393 88),Z4988,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1299 26),Z6071,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6695,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7245,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1494,Z6187,Z1494,Z1494⟩,⟨Z2647,Z6820,Z2647,Z2647⟩,⟨Z3420,Z7584,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5735 u42 42) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u97 97),Z6343,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2886,Z6972,Z2886,Z2886⟩,⟨Z3670,Z7720,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3739,Z7775,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z5829,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6434,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2940 113),Z7012,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4794 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5996,Z1129,Z1129⟩,⟨(R u44 Z2249 44),Z6563,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3162 127),Z7142,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5054,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z6106,Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z6725,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z7289,Z3264,Z3264⟩⟩,⟨⟨Z679,(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),Z679,Z679⟩,⟨(R (R Z1547 u86 86) u90 90),Z6223,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),Z6878,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R (R Z5849 u42 42) u106 106),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R Z2001 u40 40),Z6459,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3013 u90 90),Z7044,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4888 u42 42) u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6026,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2338,Z6596,Z2338,Z2338⟩,⟨Z3202,Z7177,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5174 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1406 26),Z6132,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2551 49),Z6746,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),Z7351,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z708,Z5484,Z708,Z708⟩,⟨(R Z1627 u24 24),Z6255,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2781,Z6899,Z2781,Z2781⟩,⟨Z3589,Z7646,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z999 84),Z5886,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6491,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3063 127),Z7070,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,(R (R Z4947 u22 22) u86 86),Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),Z6054,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2371 u42 42),Z6628,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3222,Z7229,Z3222,Z3222⟩⟩,⟨⟨Z579,(R (R Z5326 u22 22) u86 86),Z579,Z579⟩,⟨Z1447,Z6162,Z1447,Z1447⟩,⟨(R u49 Z2606 49),Z6806,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3357,Z7441,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),Z5652,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6300,Z1765,Z1765⟩,⟨(R u127 Z2846 127),Z6921,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z7689,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4735 u22 22) u86 86),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5968,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6528,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3115,Z7114,Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5007,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u26 Z1303 26),Z6080,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6703,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7253,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R Z5365 u22 22) u86 86),Z618,Z618⟩,⟨Z1499,Z6194,Z1499,Z1499⟩,⟨(R (R Z2672 u20 20) u36 36),Z6827,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3456,Z7588,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),Z5742,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6348,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6980,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3682,Z7729,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3699,Z7744,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z5748,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6408,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6989,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z194,Z4749,Z194,Z194⟩,⟨(R (R Z1046 u17 17) u22 22),Z5982,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u44 Z2193 44),Z6536,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3122 u108 108),Z7119,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5029 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1308 26),Z6091,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 Z2466 44),Z6710,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3253 127),Z7262,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5371 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1506 26),Z6200,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6836,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3464,Z7596,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7812,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R (R Z5838 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1930 38),Z6440,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2953 113),Z7031,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R (R Z4842 u42 42) u106 106),Z247,Z247⟩,⟨(R u88 Z1156 88),Z6007,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z6571,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨Z3175,Z7151,Z3175,Z3175⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5087 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1389,Z6117,Z1389,Z1389⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6731,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3269 63),Z7322,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z692,(R (R Z5408 u22 22) u86 86),Z692,Z692⟩,⟨(R (R Z1552 u86 86) u90 90),Z6230,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2733 113),Z6884,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z7632,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R (R Z940 u17 17) u20 20),Z5856,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 Z2007 104),Z6477,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),Z7052,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4915,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z6032,Z1235,Z1235⟩,⟨Z2347,Z6608,Z2347,Z2347⟩,⟨Z3211,Z7216,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z543 79),Z5179,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1425 84),Z6139,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2572 113),Z6754,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,Z7361,Z3317,Z3317⟩⟩,⟨⟨Z713,(R (R Z5591 u42 42) u106 106),Z713,Z713⟩,⟨(R u88 Z1643 88),Z6272,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6906,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3613,Z7658,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,⟨(R u84 Z1004 84),Z5954,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z6498,Z2083,Z2083⟩,⟨Z3086,Z7098,Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4960,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1292 26),Z6060,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6668,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3227,Z7236,Z3227,Z3227⟩⟩,⟨⟨Z593,(R (R Z5346 u22 22) u86 86),Z593,Z593⟩,⟨Z1479,Z6170,Z1479,Z1479⟩,⟨(R u113 Z2624 113),Z6812,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7574,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5692 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1791 u33 33),Z6314,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2855,Z6961,Z2855,Z2855⟩,⟨Z3645,Z7701,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7758,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R (R Z5819 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1874 38),Z6412,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2912,Z6997,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z4765,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1065,Z5987,Z1065,Z1065⟩,⟨Z2235,Z6547,Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z7126,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5038 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6096,Z1341,Z1341⟩,⟨(R Z2503 u108 108),Z6714,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3257 127),Z7269,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5392 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),Z6210,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6844,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3489,Z7603,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7817,(R u1 Z45 1)⟩,⟨(R u79 Z790 79),(R (R Z5842 u42 42) u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1934 38),Z6446,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,Z7035,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z260 38),Z4857,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u88 Z1162 88),Z6016,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2300,Z6580,Z2300,Z2300⟩,⟨Z3195,Z7168,Z3195,Z3195⟩⟩,⟨⟨(R Z507 u106 106),Z5144,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1394,Z6122,Z1394,Z1394⟩,⟨(R u49 Z2544 49),Z6736,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z7331,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R (R Z5415 u22 22) u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6242,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6890,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z7637,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),Z5863,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2015,Z6482,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z7057,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4937 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1241 26),Z6038,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2352,Z6619,Z2352,Z2352⟩,⟨Z3215,Z7221,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5314 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),Z6148,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2576 113),Z6763,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z7396,Z3324,Z3324⟩⟩,⟨⟨Z717,Z5605,Z717,Z717⟩,⟨(R u88 Z1649 88),Z6284,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2815 63),Z6911,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3880,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5959,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6504,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3093,Z7104,Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4980,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u26 Z1296 26),Z6066,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6691,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z7240,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z605,(R (R Z5351 u22 22) u86 86),Z605,Z605⟩,⟨Z1490,Z6182,Z1490,Z1490⟩,⟨(R u113 Z2635 113),Z6817,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,Z7578,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5732 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1799 100),Z6336,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2881 u24 24),Z6969,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3661,Z7709,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3732,Z7767,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z5824,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z6419,Z1911,Z1911⟩,⟨(R u49 Z2929 49),Z7006,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4791 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5992,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2240 u108 108),Z6558,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z7134,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5044,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6102,Z1369,Z1369⟩,⟨(R u49 Z2518 49),Z6721,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z7282,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,Z6219,Z1530,Z1530⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6860,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3496,Z7619,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,Z7850,(R u65 Z65 65)⟩,⟨Z810,(R (R Z5846 u42 42) u106 106),Z810,Z810⟩,⟨(R u38 Z1944 38),Z6454,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2992,Z7041,Z2992,Z2992⟩⟩,⟨⟨Z284,(R (R Z4884 u42 42) u106 106),Z284,Z284⟩,⟨Z1181,Z6022,Z1181,Z1181⟩,⟨Z2327,Z6591,Z2327,Z2327⟩,⟨Z3199,Z7172,Z3199,Z3199⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5168,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1400,Z6128,Z1400,Z1400⟩,⟨(R u49 Z2548 49),Z6742,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),Z7342,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z705,(R (R Z5457 u42 42) u106 106),Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6250,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2755,Z6895,Z2755,Z2755⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),Z5869,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6487,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3057 127),Z7066,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4944 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6050,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u38 Z2363 38),Z6624,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3219,Z7226,Z3219,Z3219⟩⟩,⟨⟨Z562,(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),Z562,Z562⟩,⟨Z1439,Z6158,Z1439,Z1439⟩,⟨(R u49 Z2595 49),Z6781,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,Z7420,Z3352,Z3352⟩⟩,⟨⟨Z721,(R (R Z5634 u42 42) u106 106),Z721,Z721⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6291,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u127 Z2837 127),Z6916,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,Z7685,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3884,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1012 84),Z5964,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6522,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3108,Z7108,Z3108,Z3108⟩⟩,⟨⟨(R u104 Z394 104),Z4989,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1300 26),Z6072,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6696,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z7246,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5359 u22 22) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1495,Z6188,Z1495,Z1495⟩,⟨(R Z2668 u36 36),Z6821,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,Z7585,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5736 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6344,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u104 Z2888 104),Z6974,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3675,Z7722,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,Z7791,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z5831,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6436,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2943 113),Z7013,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4795 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,Z5998,Z1141,Z1141⟩,⟨(R u44 Z2252 44),Z6564,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,(R (R Z5076 u22 22) u86 86),Z455,Z455⟩,⟨Z1377,Z6107,Z1377,Z1377⟩,⟨(R u113 Z2527 113),Z6727,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),Z7290,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),Z688,Z688⟩,⟨(R (R Z1548 u86 86) u90 90),Z6224,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2719 49),Z6879,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,Z7628,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5850 u42 42) u106 106),Z917,Z917⟩,⟨(R Z2002 u40 40),Z6460,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7045,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4890,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6027,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2342,Z6598,Z2342,Z2342⟩,⟨Z3203,Z7186,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5175 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1407 26),Z6134,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2568 113),Z6747,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3297 127),Z7352,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z709,(R (R Z5490 u42 42) u106 106),Z709,Z709⟩,⟨(R Z1628 u24 24),Z6256,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2800 u102 102),Z6900,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3591,Z7648,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1000 84),Z5887,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6492,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3068,Z7079,Z3068,Z3068⟩⟩,⟨⟨Z354,(R (R Z4948 u22 22) u86 86),Z354,Z354⟩,⟨(R Z1287 u81 81),Z6055,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2377,Z6660,Z2377,Z2377⟩,⟨Z3223,Z7230,Z3223,Z3223⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5340 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1452,Z6163,Z1452,Z1452⟩,⟨(R u49 Z2610 49),Z6807,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7486,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5656 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6308,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z2847 127),Z6922,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z7693,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4738,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1016 84),Z5970,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2135 u97 97),Z6530,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3118 u108 108),Z7115,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z406,Z5008,Z406,Z406⟩,⟨(R u26 Z1304 26),Z6086,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6704,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7254,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z5366 u22 22) u42 42) u86 86) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,Z6195,Z1500,Z1500⟩,⟨(R (R Z2673 u20 20) u36 36),Z6828,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3458,Z7589,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),Z5743,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),Z6402,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u104 Z2897 104),Z6981,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3684,Z7730,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34611 ok34611)
