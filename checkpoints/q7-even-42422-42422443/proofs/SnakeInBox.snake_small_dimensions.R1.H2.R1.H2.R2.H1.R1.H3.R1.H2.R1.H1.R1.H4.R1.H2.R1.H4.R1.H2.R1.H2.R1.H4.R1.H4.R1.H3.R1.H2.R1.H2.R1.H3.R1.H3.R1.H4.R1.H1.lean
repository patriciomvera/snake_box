import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 765702099828031524) (lf 57349)) (node (lf 86441664369572614215221262) (lf 6715398548333900709904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 74773166587912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 134153237332036) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1188963496839159814) (lf 3408225) (lf 801731996492890150) (lf 1188963496839159814)) (node (lf 8486322024707362447522) (lf 119853210615832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 1004400583371014164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 630578721870413832) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 13087408144) (lf 1044936275599491120) (lf 1187857)) (node (lf 1466419) (lf 131952670539872) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 122606687125542) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 666609713886167052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100065692762246) (lf 1335392) (lf 909830483788464188) (lf 100065692762246)) (node (lf 103916399648923) (lf 8855301946572114755638) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 1044940128856637490) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 747678906567671828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3408193) (lf 990882084149395492) (lf 1204359)) (node (lf 2214830105) (lf 819734305072136208) (lf 2214830105) (lf 2214830105)) (node (lf 1908935) (lf 74774039224328) (lf 1908935) (lf 1908935)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033385995) (lf 3391851) (lf 891803990382641190) (lf 5033385995)) (node (lf 1044928033423917192) (lf 113260167282716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174948559) (lf 1004423673115541524) (lf 16174948559) (lf 16174948559)) (node (lf 8121147495) (lf 9002749773083725561864) (lf 8121147495) (lf 8121147495))) (node (node (lf 82209907429036952849072136) (lf 131952334995480) (lf 7248314416) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 8855256906177794457646) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353243) (lf 105014769516586) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 8560036924712169029644) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 1044938474891575356) (lf 6107144219)) (node (lf 1423205656265465914) (lf 119853210615894) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047274567) (lf 1004418177973239864) (lf 7047274567) (lf 7047274567)) (node (lf 3227925) (lf 936830091722620948) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 8560136017098110894116) (lf 9463472261)) (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 860288693293219852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 1044949469739343952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094371930122) (lf 3228021) (lf 990885382684278826) (lf 1206980094371930122)) (node (lf 11476967565) (lf 85769960816668) (lf 11476967565) (lf 11476967565)) (node (lf 16309182611) (lf 860290893927120932) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259515448) (lf 801715505026449416) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422773267) (lf 107214867333178) (lf 1044956066809086000) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 70925010313297) (lf 122607894986800) (lf 70925010313297) (lf 70925010313297)) (node (lf 1958111) (lf 7674692288364302270476) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025429) (lf 1080977171206242382) (lf 120953527566404) (lf 33537051025429)) (node (lf 516155) (lf 122607895044152) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 945860937725395004) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 846758098370002964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 8117504231320823922724) (lf 79187223900077411688054791)) (node (lf 30239724199943) (lf 11275272216) (lf 30239724199943) (lf 30239724199943)) (node (lf 14765605004) (lf 105012756578316) (lf 14765605004) (lf 14765605004)) (node (lf 140753663541456) (lf 1099000919389798492) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301739535) (lf 3539325) (lf 990885383758381098) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 1376352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426781003799) (lf 1004423674189283364) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315739) (lf 8560136001704948105224) (lf 16846315739) (lf 16846315739))) (node (node (lf 1243006692703223812) (lf 12215148598) (lf 891813885987291192) (lf 1243006692703223812)) (node (lf 12416630952) (lf 131955220676686) (lf 12416630952) (lf 12416630952)) (node (lf 106994141370981130044981282) (lf 127556167467056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 1098955282677858316) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386137229) (lf 756690508969115664) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 747672311309844488) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 114362027737156) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 8560226080294565445652) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 7674611236765148987428) (lf 548869)) (node (lf 1564833) (lf 100065222246416) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 1004411577682149384) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639378441600868452) (lf 1004413780866187334) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 92918464454789) (lf 3514795) (lf 990883183661023270) (lf 92918464454789)) (node (lf 101716168335525) (lf 11275567132) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 860290892853379092) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 7674512142180183867400) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 927831143100301328) (lf 936852081955274800) (lf 44531361898505)) (node (lf 11289920815357025861650) (lf 100067235512366) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 945847187588923430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 7674512144379207122956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18143619751945) (lf 16107462768) (lf 103361341325372) (lf 18143619751945)) (node (lf 138001394393243) (lf 1080969471202082880) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693637) (lf 860290895269298232) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 765693303735009300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7305712384087305895972) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 864770299064221712) (lf 2214797329) (lf 2214797329)) (node (lf 1712265) (lf 1099000913752653832) (lf 1712265) (lf 1712265)) (node (lf 16040943791) (lf 990902975072010314) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3260781) (lf 91266713419814) (lf 11476770955)) (node (lf 58827831894059) (lf 131951865233436) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948497) (lf 81371108990996) (lf 16174948497) (lf 16174948497)) (node (lf 7986896951) (lf 765686706665242632) (lf 7986896951) (lf 7986896951))) (node (node (lf 114909770817677) (lf 13087506460) (lf 108858899480624) (lf 114909770817677)) (node (lf 65424767508503) (lf 864786794020339758) (lf 65424767508503) (lf 65424767508503)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 846753699786522636) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 927847087293972544) (lf 108858899480644) (lf 10537361555)) (node (lf 106115557187741) (lf 1080983764853325914) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986798663) (lf 122607895412792) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 1098959680723877908) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 936838887815807012) (lf 11074117765)) (node (lf 1368227) (lf 864776894657298456) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 122604942295052) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 1098992666073096272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246859) (lf 3252619) (lf 828755794488393770) (lf 10537246859)) (node (lf 12617859236) (lf 819750800967778350) (lf 12617859236) (lf 12617859236)) (node (lf 2007251) (lf 891817740586237988) (lf 2007251) (lf 2007251)) (node (lf 2056315) (lf 7305739390291907379208) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 119859855032410) (lf 1099005860212703280) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 12483231802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450596896) (lf 6375899184) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105473) (lf 1044912086343778316) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 119857706958938) (lf 8560226107782356140102) (lf 33537050976269)) (node (lf 1564859) (lf 122609505796159) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 105015977803836) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 8560136008302017871892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 8560235096289913225252) (lf 13355786375)) (node (lf 10846928735012479320070) (lf 12214255640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028331806795) (lf 1098955282677751820) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986913395) (lf 1099005865245966440) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723143) (lf 3441023) (lf 846774590507466800) (lf 5301723143)) (node (lf 1071961176664260774) (lf 864791195288076342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 105014367191076) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 945830694041976840) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 13087752250) (lf 101162318069816) (lf 10537312389)) (node (lf 33539064487979) (lf 16107044950) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 134153237332016) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 702640713149677584) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1004396184519131144) (lf 1597507) (lf 1597507)) (node (lf 8255266859) (lf 115455096930372) (lf 8255266859) (lf 8255266859)) (node (lf 3440943) (lf 9002956945263654748180) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 9002776810074652622884) (lf 155659)) (node (lf 1564827) (lf 9664380944) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1004417075240370184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3309923) (lf 6936804525309719674918) (lf 1138699)) (node (lf 128105521160359) (lf 92369446420508) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192721) (lf 122605479165972) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681444) (lf 738665108900970504) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361882121) (lf 1134996725959720976) (lf 103361341259824) (lf 44531361882121)) (node (lf 133603213598867) (lf 11677646894) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 1044957720237375526) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 6789140486433576091660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428900450345598996) (lf 983107) (lf 8560199080687033729084) (lf 10330428900450345598996)) (node (lf 9224227824150620029082) (lf 9298239982621621616704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 122607895085112) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 828752495953510436) (lf 2483101701)) (node (lf 6509830161) (lf 927820694518611984) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 860277698176778252) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1044957722653294666) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3285391) (lf 8560226090190170095654) (lf 13624369291)) (node (lf 12550791339) (lf 819740902141902876) (lf 12550791339) (lf 12550791339)) (node (lf 63227757748243) (lf 860280998322323492) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 765686710691774472) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233932) (lf 927831143905607708) (lf 111057922768944) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 1080959576134516782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 105014769844266) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 1044912086343614476) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 107215269396544) (lf 111057922768964) (lf 12550627475)) (node (lf 139100906021021) (lf 1135026961187274842) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 105015977476156) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 828743699860488212) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 1098968476817063972) (lf 1006706695)) (node (lf 160531180961796) (lf 85769960259608) (lf 160531180961796) (lf 160531180961796)) (node (lf 14832771275) (lf 936825694683004940) (lf 14832771275) (lf 14832771275)) (node (lf 111225898279995991998988336) (lf 1044957723190165586) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537279629) (lf 3506553) (lf 7674692304856976687146) (lf 10537279629)) (node (lf 1433647) (lf 1080959579355742254) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 1004413778584485924) (lf 16443400341) (lf 16443400341)) (node (lf 8389615675) (lf 8560117987306438590472) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 13087604856) (lf 97863783186482) (lf 12013756563)) (node (lf 66524279136281) (lf 119859653066816) (lf 66524279136281) (lf 66524279136281)) (node (lf 827459) (lf 122609103093808) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 8560181039900245147660) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 702640708586242064) (lf 8560280153176907939914) (lf 85835946946058649289785356)) (node (lf 35738222010417) (lf 630578720997998600) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257833) (lf 1099000917242314812) (lf 15638257833) (lf 15638257833)) (node (lf 3211559) (lf 1044916484390289428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 9003001990056021557284) (lf 13356032135)) (node (lf 100617059377319) (lf 704536) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 747678908379611156) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 134148204101727) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 11275624515) (lf 1044932977064558640) (lf 11745239183)) (node (lf 35737416622097) (lf 927847087629516864) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626206978123) (lf 1099000915631702052) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 8560226073697495678984) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910023) (lf 13087801408) (lf 8560226100085774745656) (lf 1677910023)) (node (lf 67624059232299) (lf 14630715482) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 1004403883919212594) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 7453223277486374420500) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 819747500822282256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 1004400582565707784) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 122610311200836) (lf 16040943787) (lf 16040943787)) (node (lf 3178801) (lf 9003056024455457079316) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 90164517273636) (lf 1204357)) (node (lf 1564815) (lf 9664659472) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 1044940126038065160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 1044957722384859206) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3228009) (lf 7305757421183091310630) (lf 5033271307)) (node (lf 128104447385737) (lf 9297942725255005323292) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513271053890756624) (lf 936830092729516052) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549861) (lf 738665110243147784) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398537) (lf 1597464) (lf 114354578554928) (lf 44533509398537)) (node (lf 1089973376418857106) (lf 11677925422) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1567320846489067610) (lf 122606955397162) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606779068) (lf 8560027917512914272268) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 16912449603) (lf 9002947960054632546364) (lf 1269787)) (node (lf 35738222026781) (lf 8855419053356566134862) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155989721252) (lf 1004413779926663224) (lf 134155989721252) (lf 134155989721252)) (node (lf 3490065) (lf 9002776801278559600660) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 828752498637864996) (lf 4630618117)) (node (lf 12953329809) (lf 9298140877041540218896) (lf 12953329809) (lf 12953329809)) (node (lf 58829979607051) (lf 1004396184787566604) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129856946225) (lf 945870277333106768) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944059559947) (lf 3482023) (lf 846770192460939306) (lf 15944059559947)) (node (lf 15772115115) (lf 1134992876326535196) (lf 15772115115) (lf 15772115115)) (node (lf 12470512451469747699730) (lf 860285396368900132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295481) (lf 936823494652854280) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1543675923) (lf 1376291) (lf 1044949469739221040) (lf 1543675923)) (node (lf 135802102669491) (lf 12214517814) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 1099000916034355242) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 6936804511016068513804) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 1135014321366990912) (lf 114356457701444) (lf 14698373275)) (node (lf 16980091037) (lf 122604673818632) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 1004411581171810364) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 7748461254658811691028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 891802893421166628) (lf 2617368583)) (node (lf 11342749829) (lf 100066832859160) (lf 11342749829) (lf 11342749829)) (node (lf 14765654218) (lf 1004423672578670604) (lf 14765654218) (lf 14765654218)) (node (lf 141303419314385) (lf 1044957723861254236) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 3375485) (lf 93465736675370) (lf 1171471)) (node (lf 61026049777679) (lf 12886278208) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482261) (lf 945860936114782244) (lf 16443482261) (lf 16443482261)) (node (lf 16980599027) (lf 7453331357280361742344) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 11677491246) (lf 8117414170323392626744) (lf 15944596496403)) (node (lf 106115288719529) (lf 138551351017536) (lf 106115288719529) (lf 106115288719529)) (node (lf 843811) (lf 115455096930352) (lf 843811) (lf 843811)) (node (lf 8657969249) (lf 936825695555420172) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 819734300642705424) (lf 1044949470007853136) (lf 85837127663781805736230924)) (node (lf 106115557171361) (lf 1004384089891045384) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080992019110461608) (lf 111063492804676) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326247) (lf 891794097328144404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 765703199339659302) (lf 13745036271621)) (node (lf 127005875314855) (lf 983064) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 1004396185324437524) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 6789032397843495747592) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 92369916657680) (lf 891813885987192880) (lf 11745222791)) (node (lf 1369129474381430800) (lf 1135012670488936512) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 104576584825608357357961290) (lf 860288695038050342) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 1044909887589253128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659591) (lf 1597526) (lf 9003002001051137835064) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 16912449632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 738671709997269012) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 1080956279210246160) (lf 778273) (lf 778273)) (node (lf 178127595151426) (lf 860290892048072712) (lf 178127595151426) (lf 178127595151426)) (node (lf 1126030764498567338) (lf 7248314431) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162419) (lf 747687702660694052) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 6789167521225479897124) (lf 90117)) (node (lf 1319067) (lf 783705505771405328) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 122604673859592) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 134148203995204) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1188963496839159812) (lf 3440993) (lf 828753594659766310) (lf 1188963496839159812)) (node (lf 8486285992611741450374) (lf 1135026961187029016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 828743699524943892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 6051198663690790535176) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 101162317971504) (lf 9346855575561)) (node (lf 63225878470707) (lf 138549740404832) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407790235) (lf 1004411579695415334) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 6789068428839538032652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 786499) (lf 936852081955340348) (lf 13745439023113)) (node (lf 138001394393267) (lf 9298140900131284402234) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 1044957721042681906) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 8560036929110215540756) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3440961) (lf 1044925280483147812) (lf 1335431)) (node (lf 2214830097) (lf 7084387473004291375120) (lf 2214830097) (lf 2214830097)) (node (lf 1630345) (lf 122604674187272) (lf 1630345) (lf 1630345)) (node (lf 16175194319) (lf 936859779543466058) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3178861) (lf 936839987327434790) (lf 5033517067)) (node (lf 1044936279962468488) (lf 10469687324) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132505178595473) (lf 1044940126843371540) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849055752) (lf 10469269532) (lf 134148203774000) (lf 82209907429036952849055752)) (node (lf 65424767508531) (lf 9297996778346138517550) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832853149) (lf 93464864260138) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 747674511205515276) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 878307492936286266) (lf 9003056046445689634876) (lf 3959644179)) (node (lf 1423205656064114716) (lf 1080983764853276758) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274535) (lf 1004423675531460664) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 990873288056373268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 9002857874867945439268) (lf 10000343173)) (node (lf 352291) (lf 1134986279257047056) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1004403881369075724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695729) (lf 1044957723055947856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206980094170578948) (lf 3277173) (lf 1044928579018031146) (lf 1206980094170578948)) (node (lf 12684976269) (lf 9298239962830412316700) (lf 12684976269) (lf 12684976269)) (node (lf 133605361344659) (lf 1004406082002976804) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466164280) (lf 801715507710803976) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570256915) (lf 113260973285454) (lf 120953527566384) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 105565599039546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600452128) (lf 105015977410608) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 8560136003903971360780) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069845) (lf 1135020366734786638) (lf 127550597431364) (lf 51129237069845)) (node (lf 516151) (lf 122608163479612) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 1004418178241675324) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 7453331363877431509012) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 8560226089090658467876) (lf 9597689991)) (node (lf 56628540203047) (lf 11677319192) (lf 56628540203047) (lf 56628540203047)) (node (lf 14765654156) (lf 76973062479884) (lf 14765654156) (lf 14765654156)) (node (lf 1153054011731804368) (lf 127556167499880) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3154239499) (lf 3359103) (lf 1044928579286925354) (lf 3154239499)) (node (lf 96218744414351) (lf 16107503728) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672326) (lf 1044925280483270692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315707) (lf 846751503984590856) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243008891726479364) (lf 12214362166) (lf 936849882932084792) (lf 1243008891726479364)) (node (lf 105565532897448) (lf 13825409102) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892581) (lf 7248273456) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 6125057704176870785044) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 1004393985495842824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 114355585286212) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 936830093601931284) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 90119) (lf 3178809) (lf 8117333094534983532580) (lf 90119)) (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 909801897895477256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 936857580520210502) (lf 1957999) (lf 1957999))) (node (node (lf 11342520453) (lf 3539297) (lf 1044926379994775590) (lf 11342520453)) (node (lf 92919941079177) (lf 819747501627588636) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192783) (lf 1004406080929234964) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867123) (lf 8117233999950018412552) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44533509398543) (lf 107212048089104) (lf 945859281344233520) (lf 44533509398543)) (node (lf 102816619585683) (lf 102266258800686) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 666609717912698892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31338296188949) (lf 16107044931) (lf 1098981670956597308) (lf 31338296188949)) (node (lf 102816351084699) (lf 9298140903429819285568) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 1004406083345154104) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 6789167512429386874900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8560090981101837107236) (lf 1089541)) (node (lf 4362346521) (lf 864770299735310352) (lf 4362346521) (lf 4362346521)) (node (lf 15638077577) (lf 860268902083624972) (lf 15638077577) (lf 15638077577)) (node (lf 16040911055) (lf 1004423676739420234) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3309933) (lf 7674737338654227218470) (lf 13624254603)) (node (lf 10994736881380318601250) (lf 10469965852) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 122605479493652) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 6789167505832317108232) (lf 7986798679) (lf 7986798679))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 936859778536783920) (lf 720655664502898824)) (node (lf 30239992635415) (lf 1080959575597432878) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072797) (lf 1004423674591936554) (lf 2072797) (lf 2072797)) (node (lf 2105595) (lf 76970377740300) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 927848738507571264) (lf 1098987168514752580) (lf 10537361547)) (node (lf 139101174472891) (lf 119854821277786) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986798631) (lf 1098983324787834936) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 6789203541226405904404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 990882084149559332) (lf 11074183301)) (node (lf 1400995) (lf 927827290380009496) (lf 1400995) (lf 1400995)) (node (lf 15772377291) (lf 891789698409218060) (lf 15772377291) (lf 15772377291)) (node (lf 62129454063665) (lf 1099000918584492112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155211) (lf 3375481) (lf 7674674290458467172394) (lf 1155211)) (node (lf 11409850508) (lf 837765199477293102) (lf 11409850508) (lf 11409850508)) (node (lf 1728661) (lf 891802892548751396) (lf 1728661) (lf 1728661)) (node (lf 8389615731) (lf 7453313342881852227592) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 11275624544) (lf 134148204101680) (lf 12013707411)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 14965833776) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 76973062258700) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 1135026963804553306) (lf 990900776921169990) (lf 51129237020685)) (node (lf 1564855) (lf 127558314950719) (lf 1564855) (lf 1564855)) (node (lf 1621357445551800420) (lf 103361341546556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309861) (lf 846758101054357524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 945846088949710884) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 12482723864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028331806791) (lf 1099000914021089292) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 1099005860212703327) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3473791) (lf 97861098684464) (lf 5301985295)) (node (lf 1071961176664260750) (lf 1080963977402253366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 122606553235492) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 990866690986770440) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 12885426211) (lf 7674737348549831868472) (lf 85771907383428)) (node (lf 33539064487963) (lf 16912449622) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925351) (lf 134148203995184) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 6936714443421567451156) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 9297861653864642740240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 105012487651336) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 122609640030276) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 990873289130475540) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 801730896981262372) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 119856431841296) (lf 1826971) (lf 1826971)) (node (lf 15503843527) (lf 945830694914506760) (lf 15503843527) (lf 15503843527)) (node (lf 7584210991) (lf 990900776048754758) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 3342691) (lf 828753595465138214) (lf 1006739467)) (node (lf 128104447402121) (lf 92369446502428) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756686) (lf 891794096455729172) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1675405039932162148) (lf 6567779555349635563528) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 26940249612301) (lf 286744) (lf 1098981670956531760) (lf 26940249612301)) (node (lf 837769598262853778) (lf 119858445107246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 122606687453222) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 738667309266403340) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428896601853558792) (lf 1597560) (lf 8117504244514963456060) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 981897974504931406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 891817741928415288) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7674611227969055965204) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7305739405685070168100) (lf 4630585349)) (node (lf 6510092321) (lf 927820696129224720) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 1004392886252634124) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 111057922941002) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3375473) (lf 1044926380263669798) (lf 13624500363)) (node (lf 11745452171) (lf 9297996768450533867548) (lf 11745452171) (lf 11745452171)) (node (lf 63228026183699) (lf 1004396186398179364) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233928) (lf 981874339434151964) (lf 1098989367538040880) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 9298239972726016966702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 93465736896554) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 76973062094860) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 1080971125838446656) (lf 945870276460675140) (lf 14698111123)) (node (lf 12953559197) (lf 1135039055815114848) (lf 12953559197) (lf 12953559197)) (node (lf 15638257831) (lf 103360468910140) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 7305739396888977145876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 7674737337554715590692) (lf 1543577607)) (node (lf 160535408844834) (lf 1134992876326060056) (lf 160535408844834) (lf 160535408844834)) (node (lf 14027415693) (lf 945832893937762316) (lf 14027415693) (lf 14027415693)) (node (lf 111225898279995991730552880) (lf 115455969452114) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1187981) (lf 3539321) (lf 8560136020396645777450) (lf 1187981)) (node (lf 26941189349415) (lf 95668786888750) (lf 26941189349415) (lf 26941189349415)) (node (lf 2007261) (lf 936853736860024868) (lf 2007261) (lf 2007261)) (node (lf 8255332443) (lf 828737105475076104) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 138551552704636) (lf 990889781804892210) (lf 14161436819)) (node (lf 66524816023577) (lf 12885688384) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 114354578513968) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 891789699281633292) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 92368640606224) (lf 945870278205522000) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 1004379691844468744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145189) (lf 108864469516356) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 81371108769812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 1044925280752042020) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 14630469656) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556239) (lf 1004393986301149204) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255332435) (lf 134155384815724) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 1597475) (lf 97863783039024) (lf 13892722831)) (node (lf 62126769446959) (lf 105564391342144) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398212635) (lf 1004396186532397094) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 936823496532164616) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691192343) (lf 13825064995) (lf 936849884811231288) (lf 3691192343)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 860290894866645042) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 7674584206371291693076) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 864783497096069136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 860288693024784392) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 127556167467076) (lf 16846250187) (lf 16846250187)) (node (lf 3211569) (lf 1098959680724369428) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 891802890870849572) (lf 1335429)) (node (lf 1826959) (lf 138548129792016) (lf 1826959) (lf 1826959)) (node (lf 1712327) (lf 1044909887320743944) (lf 1712327) (lf 1712327)) (node (lf 7449731119) (lf 108858899685446) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 3260777) (lf 7674692302657953431590) (lf 2885804043)) (node (lf 128105521160329) (lf 100066027552796) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712335) (lf 1004417076045676564) (lf 1712335) (lf 1712335)) (node (lf 138554908754148) (lf 7674584199774221926408) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 82208726765350394861289480) (lf 105564055535640) (lf 115454224400432) (lf 82208726765350394861289480)) (node (lf 8929061901273685835922) (lf 138550143057966) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567305453124927516) (lf 860285396771553322) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1139548161054572732) (lf 9002749775282748817420) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946378259) (lf 16913031292) (lf 8560235109484052758588) (lf 1946378259)) (node (lf 68723839311931) (lf 981897976518230094) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 936853738202202168) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 828743699055116308) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 846766894463025188) (lf 2483200005)) (node (lf 105563922071696) (lf 1080943082923098128) (lf 105563922071696) (lf 105563922071696)) (node (lf 12175328519692063694914) (lf 105012756086796) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856913489) (lf 1004418179583852624) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944059559941) (lf 3506545) (lf 93463052156970) (lf 15944059559941)) (node (lf 102816082649227) (lf 8855419025868775440412) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 1004400584444756004) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621122665) (lf 74774038839304) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 1376419) (lf 114356457701424) (lf 1812111379)) (node (lf 101717107859607) (lf 12214599734) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 105015306240048) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 828739301813977100) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 113262784593998) (lf 1098992666072973380) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 122606552866852) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 1004413780195098684) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 8117396136133673811988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 7674755351953225105444) (lf 4764852231)) (node (lf 15369314469) (lf 105564391079960) (lf 15369314469) (lf 15369314469)) (node (lf 120960239353996) (lf 1044940126306500620) (lf 120960239353996) (lf 120960239353996)) (node (lf 1153054011731804368) (lf 120953527566399) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973579) (lf 3391869) (lf 8560226092389193351210) (lf 1140973579)) (node (lf 91276186993368266130636814) (lf 13825802318) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134155184259220) (lf 1004418176631062564) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980599019) (lf 7674692286165279014920) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496389) (lf 13087653934) (lf 8560136028093227171896) (lf 15944596496389)) (node (lf 105565532897448) (lf 13825130574) (lf 105565532897448) (lf 105565532897448)) (node (lf 942187) (lf 122609640030256) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 9002947933666353479692) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 864770297587499024) (lf 9003056057440805912656) (lf 86322065875085)) (node (lf 141300197728441) (lf 860277697908342792) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 111057050353732) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 8560199058696801173524) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 6789167522324991524902) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 16912449560) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 105013292957716) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 6936606350433440595976) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 9663963152) (lf 909828284765110320) (lf 13892706439)) (node (lf 1369155863667154990) (lf 113260972736590) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 104576584825608357357961242) (lf 1004403883113906214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 1098953083654602760) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 14631067738) (lf 1044936275868319800) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 16107110512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 1004417078058942514) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 9002749779680795328532) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 92368641392656) (lf 221207) (lf 221207)) (node (lf 178125514752004) (lf 846751503112175624) (lf 178125514752004) (lf 178125514752004)) (node (lf 68727060930667) (lf 12818677828) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195187) (lf 7305658340891777351716) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 765702101170208804) (lf 155653)) (node (lf 1319063) (lf 783705506442493968) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 891817738707189768) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868458) (lf 134155384815684) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 92918464454791) (lf 3473761) (lf 846767993437683750) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 138546787385368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 860288693830090772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 6789068426640514777096) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854093) (lf 878307490117713936) (lf 103358656905264) (lf 26939175854093)) (node (lf 63225878437907) (lf 131952670605424) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675210) (lf 1004413778718703654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 6936642381429482881036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31337759301653) (lf 1597536) (lf 990895278289092668) (lf 31337759301653)) (node (lf 103916399583387) (lf 1135009369001033786) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047258149) (lf 122607492759602) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 747678909252026388) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3473729) (lf 90167201628196) (lf 1204363)) (node (lf 4362346525) (lf 9297996761853464100880) (lf 4362346525) (lf 4362346525)) (node (lf 15637995657) (lf 1098983321566609416) (lf 15637995657) (lf 15637995657)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 3195245) (lf 990883183661187110) (lf 9597722763)) (node (lf 1044936279962452104) (lf 119857237147676) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1974481) (lf 1044916484390510612) (lf 1974481) (lf 1974481)) (node (lf 8121147447) (lf 6936723444023752441864) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059469) (lf 10940022812) (lf 936857579513495600) (lf 114908697059469)) (node (lf 31339772698647) (lf 864786791738638382) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 122606955561002) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 765688909715030028) (lf 974959) (lf 974959))) (node (node (lf 6107127819) (lf 927843788759089210) (lf 936857579513495620) (lf 6107127819)) (node (lf 1423205656265465884) (lf 131948912312406) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7449927751) (lf 1044940129259290680) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 1044916484390125588) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 891802890871013412) (lf 11074084997)) (node (lf 417827) (lf 10469212184) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 105012756250636) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186193) (lf 114356457824336) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1206980094371930116) (lf 3309941) (lf 93465736511530) (lf 1206980094371930116)) (node (lf 12684927117) (lf 1134992876326813724) (lf 12684927117) (lf 12684927117)) (node (lf 1089990970752647314) (lf 105014366863396) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259417144) (lf 6936804508817045258248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 113262785265742) (lf 1098999263142838320) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 12483035194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 122608163455024) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1827007) (lf 891789696731480076) (lf 1827007) (lf 1827007))) (node (node (lf 18143888187405) (lf 13087014998) (lf 1099005860212703300) (lf 18143888187405)) (node (lf 516143) (lf 12818571332) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 1004423675799896124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 7674692292762348781588) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 936838889694953508) (lf 10134560903)) (node (lf 56628003266567) (lf 864786790262095896) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 122604942622732) (lf 1695823) (lf 1695823)) (node (lf 140753663492304) (lf 127550597431391) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 5301723147) (lf 3383707) (lf 1098971775352274986) (lf 5301723147)) (node (lf 131403384971431) (lf 1376376) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 1044940127917113380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 9002857859474782650376) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243008891927830532) (lf 13087719478) (lf 990893079265837112) (lf 1243008891927830532)) (node (lf 12886417576) (lf 138552290541646) (lf 12886417576) (lf 12886417576)) (node (lf 1925349) (lf 12818677808) (lf 1925349) (lf 1925349)) (node (lf 141304157569216) (lf 6272631656766815633428) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 121508719730837) (lf 7084252365015470014480) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151776) (lf 860280996443275272) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960523) (lf 122609505796164) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 9002947938064399990804) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 8560054952304818077732) (lf 155655)) (node (lf 1269911) (lf 105562780467216) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 1004413776705437704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 1004417079401119814) (lf 7584211051) (lf 7584211051))) (node (node (lf 11342585993) (lf 3162467) (lf 91266713255974) (lf 11342585993)) (node (lf 128104447402149) (lf 864783497901375516) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412305) (lf 105013293121556) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 666607518889443336) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 18143082815497) (lf 89619862126608) (lf 990895278289027120) (lf 18143082815497)) (node (lf 133603213631667) (lf 105564793733166) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 9002677717688710758412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 983075) (lf 8560181066288524214332) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 1080969471202164800) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 105015709040696) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 6936741465019331723284) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3178821) (lf 801730900873592868) (lf 872488965)) (node (lf 6509830169) (lf 864770301345923088) (lf 6509830169) (lf 6509830169)) (node (lf 1908873) (lf 666609717040283660) (lf 1908873) (lf 1908873)) (node (lf 16040911023) (lf 1044946177043005514) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3342701) (lf 8117459196424061763622) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 138548935098396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 1099000914557960212) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798647) (lf 6936741458422261956616) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674566190327676371080) (lf 864780749122306076) (lf 990902974870536240) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 9298140893534214635566) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810589) (lf 1044940128319766570) (lf 1810589) (lf 1810589)) (node (lf 2105591) (lf 936825693676109836) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 107215269314624) (lf 936859778536783940) (lf 12550643867)) (node (lf 12685107357) (lf 1080983765390327898) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 1099000916973879352) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 801722104780570644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 738671712145571973) (lf 3359055) (lf 1044925280483311652) (lf 738671712145571973)) (node (lf 1466531) (lf 981870486713761816) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 1004411577950584844) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 1004423677276291154) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940485) (lf 3424633) (lf 846770192997908522) (lf 9731940485)) (node (lf 12617859212) (lf 864786797241565230) (lf 12617859212) (lf 12617859212)) (node (lf 16443482323) (lf 1004411579561197604) (lf 16443482323) (lf 16443482323)) (node (lf 8389615723) (lf 7674674271766769500168) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 13087604832) (lf 8560136024794692288562) (lf 14161191059)) (node (lf 35737953558553) (lf 113262583201856) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 122608834625584) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1098955282677530636) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 131948912312355) (lf 1044943972449714246) (lf 51131384569877)) (node (lf 1564847) (lf 14966161471) (lf 1564847) (lf 1564847)) (node (lf 1621361843598311524) (lf 122608163848252) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326245) (lf 9002857866071852417044) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8560280132286187012132) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 12885426200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535523106831) (lf 860277698713649172) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679219) (lf 1099005867393450088) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 3506559) (lf 936846584397054000) (lf 9731956875)) (node (lf 1071961176664227982) (lf 100066833399862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978131) (lf 1098983323445657636) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732084845) (lf 74774039003144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 12886237248) (lf 7674755362948341383224) (lf 1237015)) (node (lf 67624059232307) (lf 14630518874) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 134155384815664) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 738671707312914452) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 783718703803252752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 74773166424072) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 120959097602116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506479) (lf 9003001981259928535060) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 828752495148138532) (lf 1106053)) (node (lf 1237135) (lf 9664462864) (lf 1237135) (lf 1237135)) (node (lf 13893165191) (lf 1004418174752014344) (lf 13893165191) (lf 13893165191)) (node (lf 7449960527) (lf 1004423676470984774) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812045835) (lf 3178857) (lf 7674674288259443916838) (lf 1812045835)) (node (lf 101716168319113) (lf 92369446699036) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076880) (lf 1004411578487455764) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1675407238955417700) (lf 6789140484234552836104) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 44533509398541) (lf 1335320) (lf 108856349327408) (lf 44533509398541)) (node (lf 1089973376620322978) (lf 11677728814) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 1099000915765919782) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 7674584201973245181964) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330428900450345598984) (lf 16912449571) (lf 8560226102284798001212) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 113256140816462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 891813887665029176) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 8560054943508725055508) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7674674287159932289060) (lf 1409392645)) (node (lf 10805813393) (lf 9298086833846011674640) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 1004393985764278284) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 122609103372362) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 1098969576329019430) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 864776896805077020) (lf 15772016811) (lf 15772016811)) (node (lf 12470512453668972421186) (lf 105014366699556) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 135805928259766) (lf 828737101985349640) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 936836693155217544) (lf 89620667432988) (lf 945870276460675120) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 102266795671606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 122606955888682) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 7674647252368028483596) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 105564055994432) (lf 990906273405468740) (lf 12550627467)) (node (lf 16980123837) (lf 138546787582048) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 122608163520572) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 7453313349478921994260) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7748524313849688014884) (lf 2617319431)) (node (lf 1315106069256880132) (lf 95668786282520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832722061) (lf 1004418175020449804) (lf 14832722061) (lf 14832722061)) (node (lf 111225898279994892218925104) (lf 122609640243282) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1155205) (lf 3187075) (lf 936842186350690346) (lf 1155205)) (node (lf 26941189316623) (lf 12215189558) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810581) (lf 936838888822538276) (lf 1810581) (lf 1810581)) (node (lf 8255332411) (lf 9002839845076273135624) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 846777889579302968) (lf 7748434236364146507923)) (node (lf 1405189058732695606) (lf 131954281152576) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942183) (lf 122609505796144) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8117504218126684389388) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 783705503086870544) (lf 990906274479308880) (lf 85837127663781805736280084)) (node (lf 96718788228421268288176160) (lf 860268901815189512) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638241449) (lf 108858027065412) (lf 15638241449) (lf 15638241449)) (node (lf 3260711) (lf 1098959680724041748) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3539291) (lf 9003056033251550101540) (lf 1122313)) (node (lf 127005338443943) (lf 786456) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 860280997248581652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 5460866824533992112136) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 1335363) (lf 846777889042399280) (lf 11745222795)) (node (lf 62125695688721) (lf 1080969474960392256) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626072694811) (lf 122606686961702) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889492573) (lf 945830695786921992) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838675991) (lf 13826023502) (lf 8560280143281303289912) (lf 5838675991)) (node (lf 67623924949035) (lf 16107044960) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 105015306387506) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8117306064141126238228) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 927833891879370768) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1004403881100640264) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 127550328922180) (lf 16846250155) (lf 16846250155)) (node (lf 3244337) (lf 747687701318516772) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 936838887815643172) (lf 1597573)) (node (lf 8191210140627507527822) (lf 7084369458605781860368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638077639) (lf 1044957718224109576) (lf 15638077639) (lf 15638077639)) (node (lf 110620845065368920025317422) (lf 122608834936902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5033287691) (lf 3309929) (lf 8560136018197622521894) (lf 5033287691)) (node (lf 828755251310133384) (lf 102265050841116) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948559) (lf 1004418175557320724) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 7748371176069194350600) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 10939449368) (lf 120952453627952) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 6863008546213539004462) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 860288695306485802) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609204125884) (lf 7305658327697637818380) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1946378251) (lf 927841589735833654) (lf 8560280145480326545468) (lf 1946378251)) (node (lf 68723570860061) (lf 1135020364117311566) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 936849883938816056) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 846758097833033748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7674692301558441803812) (lf 4630683653)) (node (lf 1335331) (lf 1134986279256850448) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 122604942131212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856913457) (lf 990906273606893648) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 909820588183650346) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 981870488727535644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309248211) (lf 860288694903832612) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 1098953083654111240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 1376323) (lf 1098992666072973360) (lf 3422724115)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 122607492284464) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 7674674273965792755724) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 981897979403911246) (lf 115455969345604) (lf 1286173)) (node (lf 1564735) (lf 122606687084582) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 936852082962071612) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 8560117993903508357140) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 8560199067492894195748) (lf 4764917767)) (node (lf 1026913085091496068) (lf 119858042454040) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13960298636) (lf 1044912086343999500) (lf 13960298636) (lf 13960298636)) (node (lf 140753663541480) (lf 120953527591004) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973575) (lf 3416479) (lf 9002947950159027896362) (lf 1140973575)) (node (lf 91277957943850287122169894) (lf 1376342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426781003847) (lf 990896932388569124) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 7748479262460251439112) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182728842672787832836) (lf 878307492130979886) (lf 846777892263657528) (lf 10182728842672787832836)) (node (lf 105565532897448) (lf 119860592590926) (lf 105565532897448) (lf 105565532897448)) (node (lf 876579) (lf 120959097602096) (lf 876579) (lf 876579)) (node (lf 8657838145) (lf 8560280119092047478796) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230805) (lf 1080943082922508304) (lf 1098992666073202768) (lf 121506572230805)) (node (lf 141300197695649) (lf 738665112055087112) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 122609103093828) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 909808495837659156) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 6936741474914936373286) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 105559559241752) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 81370236190740) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 7674476113383164837896) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 10939924496) (lf 936849882931986480) (lf 13892968591)) (node (lf 1369155862660497424) (lf 1080977171541786702) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 104576584825608357357895706) (lf 1004406082137194534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 6051198665889813790732) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 14631329882) (lf 1098979471933669432) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 138554572243056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069)) (node (lf 3408135) (lf 6789149498030877360148) (lf 3408135) (lf 3408135))) (node (node (lf 188431) (lf 1134999474738790416) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 1004406080123928584) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 7248535620) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277107) (lf 8560036937906308562980) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 7453250307880231714852) (lf 286725)) (node (lf 1319055) (lf 783705508053106704) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 891787499385962504) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 909835982755938374) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11342520455) (lf 3490145) (lf 936839987327270950) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 131949449314328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 1004403881905946644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 6936642379230459625480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854089) (lf 927820693310300176) (lf 909830483788398640) (lf 26939175854089)) (node (lf 11289920813158002606098) (lf 1135039058768003184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 1004417077253636134) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 666609715228344332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31337759301641) (lf 16107044899) (lf 1044938474622844988) (lf 31337759301641)) (node (lf 138001394393259) (lf 9298239979323086733370) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 9002758786880050085908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1098968476816900132) (lf 1597587)) (node (lf 6509830173) (lf 7600923328666862616592) (lf 6509830173) (lf 6509830173)) (node (lf 1908945) (lf 1098953083654496264) (lf 1908945) (lf 1908945)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3244397) (lf 1044926379994939430) (lf 10403029131)) (node (lf 1400875) (lf 10469769244) (lf 1400875) (lf 1400875)) (node (lf 1712273) (lf 1044957719029415956) (lf 1712273) (lf 1712273)) (node (lf 7986896983) (lf 747672312182259720) (lf 7986896983) (lf 7986896983))) (node (node (lf 114908697043081) (lf 10469531676) (lf 1044943972181000240) (lf 114908697043081)) (node (lf 65424767508519) (lf 864786792409727022) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 1004411579963850794) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 828739301008605196) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 990900775847247940) (lf 6107389979)) (node (lf 12953559227) (lf 8053850198) (lf 12953559227) (lf 12953559227)) (node (lf 7449927719) (lf 105015709368376) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 81371108605972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 909817289648930852) (lf 10000375941)) (node (lf 1351843) (lf 819740897712504856) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 76972189843468) (lf 15772278987) (lf 15772278987)) (node (lf 70926084186161) (lf 122609506025552) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731940491) (lf 3342709) (lf 1098971775351783466) (lf 9731940491)) (node (lf 103365502861452) (lf 11678318638) (lf 103365502861452) (lf 103365502861452)) (node (lf 1810643) (lf 122606552907812) (lf 1810643) (lf 1810643)) (node (lf 13872528070710125199416) (lf 828737102790721544) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 13087604822) (lf 127550597431344) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 131953878499386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095471648) (lf 12818350128) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 936825693676273676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521685) (lf 131954482479190) (lf 134148204101700) (lf 51129505521685)) (node (lf 1581247) (lf 122608834625599) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 1044940129527726140) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 7748479269057321205780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9002947946860493013028) (lf 11208302727)) (node (lf 56628540137479) (lf 1080959575597105176) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 127558314983528) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 3408255) (lf 828760191729549360) (lf 3154239495)) (node (lf 855780147877691534) (lf 16912810108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 1044957720103157796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 936823494653018120) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 12483584058) (lf 1044936275599589432) (lf 10537312403)) (node (lf 1531963) (lf 786518) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 14966161456) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 738671705970737172) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730829) (lf 8043483056850111528976) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231119008) (lf 765686709819359240) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960491) (lf 115461539381316) (lf 7449960491) (lf 7449960491)) (node (lf 3359023) (lf 945837292856688660) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 765702103854563364) (lf 286727)) (node (lf 1269903) (lf 113259361976336) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 936823495659749384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 945864779774967878) (lf 7584211047) (lf 7584211047))) (node (node (lf 756683911430455428) (lf 3228003) (lf 1098969576328527910) (lf 756683911430455428)) (node (lf 101716168335497) (lf 927833892684677148) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434513) (lf 81370236354580) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 9002677715489687502856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 26939175837705) (lf 1080953530431176720) (lf 1044938474622779440) (lf 26939175837705)) (node (lf 133602945163411) (lf 113261375242286) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 1044926379995160614) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 6567779557548658819084) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 84626873552489231146975240) (lf 1335416) (lf 891816087560699964) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 1080969471739166784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 101161445654584) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 765693305077186580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 6936804524210208047140) (lf 1409359877)) (node (lf 4362346513) (lf 927820693847523344) (lf 4362346513) (lf 4362346513)) (node (lf 127557309087880) (lf 1004384090159480844) (lf 127557309087880) (lf 127557309087880)) (node (lf 16040714415) (lf 1044946171204460618) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3211631) (lf 891803992932794406) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 7084369465202851627036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 1004393987374891044) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 7674611221371986198536) (lf 7986667575) (lf 7986667575))) (node (node (lf 936828446616682632) (lf 878307490923020316) (lf 1044946171204288560) (lf 936828446616682632)) (node (lf 65424633159703) (lf 1080959575597514798) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353181) (lf 1044957720505810986) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 990868890009862156) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 981891934036115520) (lf 1044946171204288580) (lf 14698127515)) (node (lf 16980091067) (lf 9298239996915272777818) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 103358656929852) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 6936804515414115024916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3457359) (lf 90167201792036) (lf 1105927)) (node (lf 1351717) (lf 85768349646872) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 909804096918732812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225344864161882050265136) (lf 1044950569250971730) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10537279629) (lf 3449251) (lf 7453331375972059414570) (lf 10537279629)) (node (lf 12617810060) (lf 95668786692142) (lf 12617810060) (lf 12617810060)) (node (lf 14832787605) (lf 909832139095752740) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 8117396129536604045320) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 131954482937968) (lf 936846584397201458) (lf 12013723795)) (node (lf 66524816023607) (lf 12885606464) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 111063492804656) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 7674737324360576057356) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 131952334995552) (lf 1098987168515063878) (lf 51131384569869)) (node (lf 1581121) (lf 860264503768612872) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 1098983325056270396) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 936830091722784788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 990882085223497764) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 13825064984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 1004392886789505044) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 134153237332076) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 3539327) (lf 990889780730806320) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 864793394311331898) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278171) (lf 1098968476817285156) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084797) (lf 1098953083654275080) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910035) (lf 12885450816) (lf 8117504242315940200504) (lf 1677910035)) (node (lf 33539064422427) (lf 131956025983066) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892547) (lf 860288695843356722) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 7305649324896429572116) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 11275468816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 122604673695752) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 120952655151172) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 1044916484659019796) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 846766893926055972) (lf 1138821)) (node (lf 1826967) (lf 131951059927056) (lf 1826967) (lf 1826967)) (node (lf 15503777927) (lf 1004423672310235144) (lf 15503777927) (lf 15503777927)) (node (lf 7449960495) (lf 1044943972181205062) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885787659) (lf 3211625) (lf 846767993974652966) (lf 2885787659)) (node (lf 128105521160357) (lf 95667980976156) (lf 128105521160357) (lf 128105521160357)) (node (lf 1513271052884099088) (lf 1004413777510744084) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549875) (lf 6936714436824497684488) (lf 16980549875) (lf 16980549875))) (node (node (lf 26940249612297) (lf 548888) (lf 111055641018416) (lf 26940249612297)) (node (lf 1089971177395601554) (lf 131953073193006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057693) (lf 105014769352746) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 7748371178268217606156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428900450345582600) (lf 16912769148) (lf 936852083834486844) (lf 10330428900450345582600)) (node (lf 1548349) (lf 981897974907617358) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 1004411580903374904) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 765693307761541140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 12953329821) (lf 1080943082923016208) (lf 12953329821) (lf 12953329821)) (node (lf 58829174300683) (lf 860280996711710732) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129856946257) (lf 1099000918181838922) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155085) (lf 3457393) (lf 828755793683021866) (lf 1155085)) (node (lf 12550758539) (lf 981870486714236956) (lf 12550758539) (lf 12550758539)) (node (lf 12470404365078690807826) (lf 122606552743972) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 846751500763267080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 990906273405468720) (lf 1204243)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1098983323848310826) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 801717706734059532) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 107215269593152) (lf 1044949469739221060) (lf 14698111115)) (node (lf 139101174472861) (lf 1135039055815180400) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 891816086688284732) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 7674674278363839266836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 8560181053094384680996) (lf 4764803079)) (node (lf 1315106069256880132) (lf 1376280) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832771213) (lf 990868890211549196) (lf 14832771213) (lf 14832771213)) (node (lf 132507192074449) (lf 1099000918718709842) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286285) (lf 3219847) (lf 1044928579018194986) (lf 1286285)) (node (lf 61026049810447) (lf 12483625018) (lf 61026049810447) (lf 61026049810447)) (node (lf 2007189) (lf 1004417077119418404) (lf 2007189) (lf 2007189)) (node (lf 8255135803) (lf 846751501300236296) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 11678277678) (lf 7674692312553558081592) (lf 1220629)) (node (lf 1405189058262908952) (lf 12885884992) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 843843) (lf 115461539381296) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 8560226075896518934540) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 9663873040) (lf 9003002014245277368400) (lf 85837127663781805736280076)) (node (lf 96718788228421268019740704) (lf 666607518017028104) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175145129) (lf 122608834625604) (lf 16175145129) (lf 16175145129)) (node (lf 3309863) (lf 8560181044298291658772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 1098968476817391652) (lf 13745036271623)) (node (lf 100616656707719) (lf 16107044888) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 765693306889125908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 6051162634893771505672) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 101159633616944) (lf 13892706443)) (node (lf 62126769446929) (lf 105564391538752) (lf 62126769446929) (lf 62126769446929)) (node (lf 67626072629275) (lf 1004400584578973734) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366109) (lf 990866692060708872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 704547) (lf 990893080339775544) (lf 3691175955)) (node (lf 94902964506261946789871642) (lf 983136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990851) (lf 122607492431922) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8560027921910960783380) (lf 3318163) (lf 3318163))) (node (node (lf 516129) (lf 92368641196048) (lf 516129) (lf 516129)) (node (lf 1728707) (lf 846751500964691976) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 127558314950724) (lf 15772246187) (lf 15772246187)) (node (lf 3326257) (lf 6789149506826970382372) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 945846087204601892) (lf 1138823)) (node (lf 1318945) (lf 8855256889685120040976) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 105012488142856) (lf 14027382921) (lf 14027382921)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885902347) (lf 3342697) (lf 846767996659007526) (lf 2885902347)) (node (lf 1044936279962468516) (lf 105563585773596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027448465) (lf 990873288258060308) (lf 14027448465) (lf 14027448465)) (node (lf 8121147507) (lf 738665112927502344) (lf 8121147507) (lf 8121147507))) (node (node (lf 82209907429036952849072140) (lf 13086933016) (lf 127550328700976) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 7084369475098456277038) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810651) (lf 860290894329774122) (lf 1810651) (lf 1810651)) (node (lf 1056887) (lf 7674593209172499939340) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 1080963977066709046) (lf 990895279363031100) (lf 3959660571)) (node (lf 68723839311901) (lf 9298239990318203011150) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 1004417078461595704) (lf 7986815079) (lf 7986815079)) (node (lf 3195157) (lf 81368424251412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 8117414159328276348964) (lf 4630814725)) (node (lf 303139) (lf 1080943083460100112) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 1004400582834143244) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 1004423677142073424) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206973497100812292) (lf 3178869) (lf 936842186350526506) (lf 1206973497100812292)) (node (lf 12684976293) (lf 1080949679992864796) (lf 12684976293) (lf 12684976293)) (node (lf 14698569875) (lf 1004403882979688484) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515496) (lf 6936777487219280986120) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 1597608) (lf 115455969345584) (lf 5570207763)) (node (lf 135801968418983) (lf 12214796342) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 105015708942384) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 8560117989505461846028) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 113260637192270) (lf 1044956066809086020) (lf 15944730714125)) (node (lf 532543) (lf 14965792816) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1004417078730031164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 828743702544842772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 7748569349845961801764) (lf 4765048839)) (node (lf 1368103) (lf 131952670539800) (lf 1368103) (lf 1368103)) (node (lf 120960239353996) (lf 1044957718492545036) (lf 120960239353996) (lf 120960239353996)) (node (lf 132507124957392) (lf 122610311331932) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3154255887) (lf 3506557) (lf 8560280135584721895466) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 14631108698) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834326425623) (lf 990882084351082532) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 8117414143935113560072) (lf 16980598971) (lf 16980598971))) (node (node (lf 1243008891927830546) (lf 107214061355054) (lf 9002857885863061717048) (lf 1243008891927830546)) (node (lf 12886417590) (lf 13825212494) (lf 12886417590) (lf 12886417590)) (node (lf 942115) (lf 122610311200816) (lf 942115) (lf 942115)) (node (lf 17249050865) (lf 1044912086612508684) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730843) (lf 79172890460176) (lf 1099005860212736104) (lf 121508719730843)) (node (lf 869299194305118368) (lf 1004392885984198664) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 114354578554943) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 9002920916466635718676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188963496369373188) (lf 3375457) (lf 7674611237864660615206) (lf 1188963496369373188)) (node (lf 6715398561535624495238) (lf 1080969471201902616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 122605479002132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 8117197971152999383048) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 9664225296) (lf 990893079265738800) (lf 7600842263877932630150)) (node (lf 1369155863667154960) (lf 131952670539862) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510733439179) (lf 91265841004582) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 6124985642184786214924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 786467) (lf 891816085010546748) (lf 12282159239)) (node (lf 103916399648939) (lf 16912449656) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1004423675128807474) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 6936723450620822208532) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 95667175669776) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 105012487815176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 14966161476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 747687705345048612) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p35364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72479751e7836a479a98ac19f03a94c46113888b03aa1ede41587b6a61708cc9854e8b8dbe0e3a2a4c5350a9139fe310861f0af5296e44188cd919e233252cce7f14b60d3c52c4e7f86a60d445744e75a62239fc0e681cf1ce939fe74581c91cfd4c4e2d985d8a6233a1c73d81cb1dbd4c3e0338043011d0ffe1f5803d02c21f9c1ff4aed95da2982986c75f0e294a263af92890b7615ea985c5350eba151494883d4a6130fd42fb857a87230f241c85307808a019c0474af78bc6025c2b082ad11261f9640e87e495db2bdc1a68aeca60b0084047530380ce0a122ddc5bb0b6e1d1a980c2b1071d0c1e122830696530bd459452ff8dbe0e42944c75f25114bf63b083e2a5f722743c3c87d0f0d4be612485b305014bde06f82e0a5eb16ac338832d0ac209bc3bd889287270f241c952f387921b7c1c952f1835a07ba176c3cd05d94bbe1e3823707bd4bb62c185cca5d7043c4f689f305e627e2974c2e925cf18b4314857aa5cb090c04b82aea5c7160c1ff52e1848e0a241a2828688f3113c23c8462a5bf48a43c552dda5ba3ad40888f26a5bb045408c8e78a5b74b6c96e8b3706a62cfa96ec34d06a22d5a96dca7914d20d3c53652d9809605aa96bc74d0e01485e1f785eb242e4b4a1fec03907f94b561e4867b0cfe0e3a969c24301460aba3b4c5890bc60fac121809700721da241ac87d106949362cb869aa3ef04fc01d924d248a05823d2c87d0f49223e1f581cb24a64a143f3c8370f4f20743d347df8b7a47da3cbc7610e3105de24882310eb214d430983c501be0d9c43f888511ca22e43dc87e711c61e5c45b92d105c2047c09086510ca60a9c2d18055012e00b42f1857f055e1f8c3ef887d11921dd444787d30026158413781770d52080439481990d920e4a968c613078a0bd406f82dea59f03c409852cd876e4b2e3b083e4a5931d441e952c78a6a1d642488546a58b08e41f252c387d60ff62c483fc9e573cac1629104a4e7025c93952238b0e488a960c1350f394afe1f9853f08311fe605182ac826b23543fc412f826a081c09752bd848e012c12e52bb81e604b295cd2b90b1e162c8e352b9a09e161c82852b7a56e46e42c691dca56f161c2c491baa56b054c262433387860cca959c03307fa01ec958c781105d4a361df928ca55f00cc1fe529787e614fc94b8d06a55b0cdc8fb52ab805247f41878344a553207c953c8e50fcd4a9629a854703a64a8e44087b191ba1ec2950c6db0db215ea94fc5ef0c610a0e1248282a3ef09248fb43e7878e0f9a94ec5930bb101b61f98239026601b40798418a53708e409a5299834213f2241c53f01fa120a94bc07108314a5637084bd0a114a4e29a8233251a151c948c827110f2224443528f876a1c52946c23307ad4a2e36b81a706f14a2630f8746a50f1a140a9831683e703c411c812a83e307c410181f2a4db15849368606a50b04f40b152838b5a017c208528184aa49fe03e927d8f8a1e0646b8780a4f718943305279914e1f1a93bc86311ca1ea293ac6f70c0d49ce0168111017d49c641c882c8eef0fe441a877724df1f2c12a43f987d60fe2936c8a311aa2232935c6430c0549a637b869484af08fc01b8256a4cf1904932c5e10c0510061f58400a4c7178c30152618df2181292fc5a324bb190c2e5525b87fa181c92cc831114f232445352558df21a523edd2550fb51dce3b988c30d291da615787db0ed220b42005257821e02fa420c84124ab235441652538b1a00f420052518d061ba418c524f827e058a926c58f04ad492e11382010a8a1ee4472887ea4930fc4335813f0975491e0b192458f921e8e45887a2a487030c42088d50f1549060e580c4a47f1eb444488d0a47b127491dc6230cc148e6103820505da1cf41a352378c4a0bb291ac3c302e61a9419a86c51006239446546098dba1422302c6090a9a1812332d22b02d5197e32f872f0cc948ce2f08606a463154c2e5522b8292051c10e47cfa4561f3a241c62f0905486e1e682ea8e3b14fc31784868e371c6c395871ca3df09348f740098012000c90d47d98a7e120a3bdc77b0fb148be3eb883f90fa20fa907d20f0fb548b646a884090731da441c4007800e00042d1826ca457235444a50078bc61784803522991aa1f6a913c83b108548662f19218a44b001c00185e30559488e37c860690bf1dcc42f52218012000490fc5a1081d225e2e6876d8eda225a90ec5cd0aaa1a3a3fec7730ff920ee3b6883aa437178421f47d18fa2235c3fd52199146181a90bc43f242b21243f15213806600c40168f12a4232104907c8d51145483646b87d085cf0f3417348498eee2122905c7d111ae1f72904c7530d81481e46a87ce90171f3c46a880aa40b23243ef52038e9e1d642ff41238246480644291ff91721e5a8fec17f02fa00a21f2c3c707c947ee36e81af0a1147e606f82f1024147de0388284a3eb0ea411b83e491b3203c47288d887ab0efc1ea51f382960c5a8f8c085011200a28bdc64b0c9245ea8f7c14b0cfe0c5a8f6c207041e07ba8f5c33706bd095611f8254a3d309242b6830d050d479e399872b056e0e4a8f2c7330e5606b41c851e3a3c61924320910ea3c7444432591a0940f0bcc17b8a069d070a2416743fb87d60fea73bce771d0600b40188efc9d0739dc74180371ce939de0178035007639da8f0c23307a5) (ReplayFast.packedGroup 6 0x181a9cac22727294ebe2228482a75b22ec32953ab888a1c860dc86e90a15195606981308c9f1954390864ea75308949d3c75b07a94e963cc8826a7471d741ea53a19cfe129422c865b0896173c2bd539f808a09729cec0e1072e0ed45ab83d5104e1e64428811f08ea4e6e05b9399886211829cbc6990e254e569639393a546075a9c8c48d09222dec91e8b62a71f151c44387eca71b1d741ea938ba522151a9c4c0e108e94e1e45b8652a70b034c231538396e21b742855381a6ba047a45ec82911794dfe0229356a6fb4ddc2a4537b8f5a209a9bcc54726ef221c45d53758c4a486a9b9c62f24354dc630d82e0a6df22043d8887f101e0e5c1d38b49033e1b441bd81d7054e02dc165536d90be20ca9b5c54526d31c0c9b3c8b111014d969639363a40204829b0c4a50cbd4d7e25392cea6bb03845b1535b906a1ef23f2c7e50f7d4d6602593578b2a09729aac17503214d4e3e0887ea6a306bc5b8534f8ef221fa9a6c06300ca08729a5c16700514cbe3ba87bc8247124409192c6a603080444852f7823e19443cd88bca5eb188c24252e981be492a971c01f011d4b862c69326a593038409052b38e9e4abe28b8544a55712945bd52a58c4a0ba294cc81711154a4e0a9868506314a2638085870e0505de1e48176a50b09249444af784862bda23cc3f508f14a069708282a4eb0f2c955524b8a6a492a92dc3eb24b548762c0921c85d70924175524184824bd291cc3cd25d148d611392a4a43f0fac959521780624a028fcc035248147de2c39268a3c3161c93a4aed877e4a4a52cc351246923be1e4932e91db00cc97148eb8146485a474c3c525ed239e1e6930091cb296457648e3877e4b2246ec23f23ed236e1f592ae911f00f444747f98bd61fe246bc7630cc1235629b9298919f082491c48c987da487a461c58f04a922e601e92849113161412a4251847e09421ebc3bf07ad0b7e1e282de8557090c15542af84860aba156c2430559110e1f7844290fb08bc8fc45478a6a151a205c3ed081510461f68410866b0f0c19a426f848209ba135c24104d509b6120826c84d3090413442e1878a0b8216dc3c505b510fe1f7843e86630f0c19842dd878a0b72129c23f04a50c26122830890e70efc8f043d3877e0f4a415c03d07f512e61f884b8881b0fb4206440f87da103a25ac3f1096912de1f884b689fb14dc27e44758a7611d227cc53709f11ee641587b8905320ac41448179056205a404c82b10111fbe41587ee8f3720ac3cd4201911208023dac8890f6921464448850903b2224439479991121e623d6c8890f59004e40e80129037207440d47f7903a1fda3e6c81d0f991e4e40e87928f1320743c44801903a20023bac87d0ee91e4643e879090c321f443048b7917222da427c8b9109d1fae45c87ea90cf233c43345ed91ba17b2458c8dd11b521be46e886e9023237440847c191ca1f023bcc8e50ef121b6472886c90c72394431484d91ca2132407c8e5101d200e4728802915f22c4461487b916221ea40cc8b110312036458880c90f3232443c48579192215a422c8c910891fd646487f48f1f23243c7461d91ae187242ac8d710a91fce46b87f28ac323542b0476791aa1d9a42cc8d510b11ca64758728914323bc394489391ce1ca2448c8ed0e51223647487288f83238c394461d915e18722f6c8a10bd9158644685608f7f224c2b047bd91221582100c7bf04011eee3de82008f731f04100477d8f7608023bcc7b9040101863be806080271de400947758eea004a3b8c77100251dbe3b780128ed71dac00947678ece004a1bec3c106f90dde1e0837686f30f041bc437b87820dea27dc53709f5138e29c84e289cb14e427244e78a72139a23bc53b08ed10f61f7843c88830fbc220443b87de10ea25dc3f10975151629a85448a8714d42a1531984664c62745c3c91d15182629e8608a60f0a2c98352fd878e4bf2981c24926054c261259308a5ff0f2497f52ad8b7a4ab2963c231258d4a363ae928ca5a717ac96952cf84724b3a95ac6852569494e1f59252a52b162c12b5251849a4942945c3c125154a0e1f69282a46f14f494a51fb879a48da294c52923f50ba61e682e885df0f34177425d848e0972243c53f090d141629e8504889f0fd422751f3849a47ca240c53f090111fe29f847e890b14fc242434387960d0a1a3c3cb068d0d261e58348872b0f241ca438f87920e3a1c6c3c907190a16124828485030924140428784920a1a189c24d06250c5e1268316898b0fdc262427f849209fa1a0c3cb06810d161e58344a3eb0f248fa431b849a0c6a18ac24d06290c661268318857b092c15e441987e610621f0c3c707c10f8e1e383e287bf0f1c1ef450d8a7a1432284c53d0a11141e29e85068a1714f4285531d87e64c729a4c59725794b3611b92cca50f093494353478b261a6a960c13d060e4b040b1534583224d0e44187ab919e1eaa175c27f050a16dc1755341894e04ba99fc03d08014cf60b1933b8fce100299cc13f07fd4cde2c985d90ada1a6a99ac8bf0d254cce4038869911221a2402c8cf10094cc6312865ca65f0ac41c6532d835a07a2995c1c91d014ca613f8281002a158c12e53278d261004992c83511894c8e09e83fea64308dc1f2531f8f4a231298ec0710b7a106298dc0f901ea00a298cc5350eba151298bcfa3221a)) (q (ReplayFast.packedGroup 6 0x193e3b183e48c1b186c16f43778c1a2864a03940316ee2dec3ac864f16fe4aac9668b571432501c0428993131e035c29881f123da0b3c38d804b26920ddc1eb88270f32126c9c0464f8c1a2ddc5bd87591432501ca0192ab01ae193c5ab823726a214b479753f3816e11829f0c76d0f89183605b8b7716f61d6450c940728064aac0428993131e18345ab864f16fe14c40f891ed059e1c6c025934906ee0f5c413885127c13a0e39782ec8c9f021432791ed131a2d241cd8991a7ca4e8a4c6c1ad27e5193e042850f271a0b341cd82b11691183605b8b7b0eb22864a039403255602144c8898d046e4bbc96683e516fe1cbc9ae935116924b1c368887f11022214407886d116222dc29681ef03e247b40cc81af24360bb45b882a709f613f41be867701323a0c32886ff0c9e1834308860f0b0210fc424c8490f793a0e88686f9059e3a0c9a49144a80f08c45bb5403a8062c62373c6e70725500e5bd8a1925562ddc06b9402a80b02dca01c759010a50042a45351810a143c288935103dd500643f92a725a24ffe15382cca7fb1d9c3e18254a7f7037c30992f687ab0e7c3a883d4a7f3088c9f78619873a18629fbc6e907254fd606f82f1023d4fbe28b874f0a8d4aae55592ab15c94d76158872b0e5e0e4c10793c8a5572ddc50c92ab16ae4cc45bf84a526b94e0e042850f0a261c6436e8b70a6bb2ddc50c8223010a26444c68b7b05ee4d741cc8b4927062c6406f8177258e073c289811f16e21e540dc92a725e64f9e15392d0a7071b7c15892f3059a083c22b93c90e5e1c629aeca1916f60bdc5bb875d04464cd49d3850f104e21449f080b709364d72998c75d044602144c8898d073e145c99a938d0a8e2dec178861916322d2431282b127920ba4164820f051a0e4c3959330a55702149f3820314f24fbc5bf876107c20d649558b3f02e60f0c042852b09362d8c9c181a1033e2dc45a48609250e4bfa9c1c0e10c2214d411187bb0ef2213c43f8475258e10c42899382a7df4f9c10382030446145c3a78547255621fc40792a7010a26444c693ef27ea0e745a4817727e62c620bbc2f502ed4fd628b8085221a0bd458c93ed16924fce15893f1a7921cdc1c953ed8a2e067c9ca80b727d94fbe042845727da0e745a482cd05620a9c9688b18a7db021416682a725a22c641588b4927d7067c9f4c6d106f54f9e29a8223010a0f941ef872b0ec61d841ac8b7b16fe29e459f8517078605cc963887f109a126c5b1861101c21de423a81990342067c2188b71169214349438390a7bf0f5438188b110411ab62eb9360810b4f7c3568084a47b1d7c91e535da6ba4f2a9efc4a501094ece4288890a577223443384e6810b2dec5bb808527bd03460d793b2810b021457284890922122c50c8b63046a034404692baa7bf4f7c04280d115ca129c9e1537da6fa19429efcb7b16ee1d641cb8a1904624f7c5ab82f7274e4f9641393e3910e15229f0ca1916f6126c5b1861101c24e6423a53df876602129d7c49b275d4f762a493dba68606529ecc76d11494f5e2188474a7ab16449cbc03f0eed4e463e688368cab4a9c3ca4085a722286432a8085075e2b943af84a901a6197c330927b025e187c14c82cb057a02cc295845ea7232ddc32a80850ebe4e4432a80850ebe0ed45ab8ae5272e0bc458c85d726614f4e15a85f8a72f19541da8b57010a1d7c5558225072e264c4c79397271902160428b76a7a30f4c9ced37b03290dde1a592db04e20b9c17682b30e7a02268fe8346810b4e7457288e1273a2dec32a83af16920ed45558ae51326263c1bb850f0a262dc406993d1025e117c0428089089a00a40d984bf0c114f46253939ca76f03ac23b437796ae1d6c0cf822515ca0e5c2a3938d10fe222c179880f10522c6443980f106964b6c13882e705da0a9c39e837706020d0a9cec39716f62aac32a83b516ae286417b875b044a2ddc24893350a1e144c5b893b708b211149ce53b78caa2ddc50c8b7b09224eda9e2c6e90a194dbe2eb86628cab1954471cb7b094a1ab69e38ae48c331b440cf83c10a2e1d3c113853510fe220440787b111620dec1bc81d503ae1c0c3809289012e178c336813d0c06228c91481350ac20ab418386ad0c321f0232acaab16fe2ddc28b822715ca0e5c32a8b5707764cd450c80d3278a0e5c5ab933514321d3c5728547271a222c17988291632238c15880f105ce09c496d533589220bdc9c646558a2e1d3c113853515ca0e9c5a483c1033e1b449e89335143208e40698655259e4a6c9e280d9042a2c642a3861314f221fc9b787c10ef20a54145869d02e60d1c59f5335874e2d24368819f0782145c3a782270a6a0e5c4c8898d266a4b1a9e8c6d1033e0f0428b874f044e14d41cb8991131a12242a3933590fe220440787b111620dec1bc81d50e064b5c94485e30cda04f499a81350ac20c1c356860f0f814f3e3568306a71318449c453cd85e2037c9e5c3d5274a047a188c6e303620c441ca53c98562486a9e3c5d70cbd238606993c48f6f1c0c3db88e0a78b12249e1c08d025d4e860d386d706f54e5e287851316e21b749e1939727414f0e28786970e254f060d384fca77f019c14153bda4e2103a9b4d3690a8d4eee2d98282a77305d40ca53b7894e126c50c939d96c618449ce53b58342145436784fca767111428553b1a4f2) (ReplayFast.packedGroup 6 0x1c96118848d0e49513e357817b0669513628b81d6a89705d435184e48f6f0e743db48099012222a9c9c2270342144c9c98544a87b0d44a1e54498332142aa23c35102e61a9419a54458d4650fc468888710d215240fa84e494a7144452954438d9e4da2a20c22d032950fe35186c0a87b05cca1dc75527bb08b49ee5439835a0e4aa1bc62f01fa1212347c58d08024c943474993932610029d1c23327454f0636b93c0a5ff06b497f5435845e4b443ad92a7103e0f5aa19c52b2863111422c542fa402047a9a7c17b0d5e080440383328f6714d40ba934f0a91063e0cf83c104461ecc0e88105021e1df43d5818e8f671ecc3d787ab0ef2041c0c7542d80aa09baa0ac62f282950ae1738215069150a617a8650a80350040ea542782fa0d02a12c475109f213c44252f181ae0eb4978542382960c4a9b3c54526ce1c02a10c8091141507e26284daa6d31d3c9b4427b85da09cc13d8360a83b4c6c176541b8e6a1422a0bc3f707ea141aa0ac0fd05d9504e06b81f0a81f07f4090540d87660f92a03c02102d550163dc8852a6e70d641f3872d0e5e4dcaa00c7b510291ede0cf86d10f6e075a9cec7ab0ef94e4621880b708b94e3e1d39108a71b0acc90d53838f6222042a253818782203c3bc837902da0c041a2535184e20ba4173873d26a1212623b84750b422124220537384e20bb49a8c215068d4d3618a831302a248da998c1a306f14bde1d39414a2570ac47aac0fd26e53cbe01c8b7f88022dee05f8b778f2620da5b8c83708012b96157805514331dd43f149938b9a238e3b6882e91c301d412f85c10545021657288e31432238404248e39326238a5b1d2db21e92d5e9ce83d696934d340474b19a6ce1512555c415090129e62958718932702142488b76931f08cc9c64377856e503a042c08501a602141bb812f011a2b92477c86f11011c96070811e8a1b4e4420040858a1a2d5c50c8a790e4a035c1bb82f716f60bc458c8b3f16fe2b940428993131e23bc5a4839b1e82043c76d82cf0532197a392c0d716ee0ddc042910916ae264c4c78725163223bc5a4839b16fe0ddc29884628e4b2d5c3ae83771e5a501c04280df280a2dec392875f0cc20b343058737054e1c6416f850f271d1c961bb808522122dfc89d86fd0e4929e62868b5714322aac53c82f705e22dec5728b1906ee2cfc5bf933116ed2cfe3af927a94f32aac2868b571432501c1bb808522120e7c1cc8b7f169229e405b8b3f16320ac485f92f3041e06e40da921b16e2182c31286290c5e2dec2278b630eb644ac070843325a6047c97b92290f32228c45d86070afe194a59fca19155614345ab808506ee44241cf8b7f14f202dca0393f523fe22145bb808506ee44241cc8b49073e2dfc3ae85470a1e144c0e68b711f4206e430484d10e3529e6042837722122aac79681cf2705143650c850d010a08dc7978b7b259a4bbc1a58b77280e4e045728359167e29e41e1817301ae2dfc29a808526a24b1c441887f0f5650041bb852d1ea95006082810f0ef2063c0cc815703d14e0611b92cd16ee035c5bf935106ee1c9629691368a1b28645559381010a2dec3b183e514f2082c10183e116ee14d4a0383772802220c43f88050a1a49ec58c450d909a0d2c3b183c7010a0f1406f8ae506b22cfc0b987790342067c5b88b490dd20e4418092870666143434e872508621d1c23a862316c550061bb80851326263c9f78b7f0cbe198439b930d0b261a5c73f53ed8b2a0a5c95e5381a70228629c1c52b226d4e06555938115ca503405b8b7727060214a008b19282a2d245bb940706ee4b1ca0993eca82b4d7415883e50406081c9f853f78e6e4f229f6d2c710fe0ddc0429193272a4fb40cc81a1033e4fdc5b8540d96ee4e0c042940116322b94a0a8b4916ee501c1bb92c7281a504e43f941710da0384a098b62a82b4d74a0a9419840e0f92a0bc08516ee14d41e0819f073a1de45bf876114f20f840b98359167d50569ae82b107c20b1c14482e6a81b02145bb92c710fe2b94a008b1906ee3d048c9810f1db64fb4163940d052a081c1ef53ed901e4a9c15382b11692067c9f6837b16fe1b5c2928b70a7032aaca008b1916ee5054a008b1916ee4e049c1c51727054e0605b940706ee4b1c89b888508aa47fc2419380a82b02141bb910915563cb40e792c710fe2134436941316c61844070847508621172a09c4830c5e03f4218844527922dc45a486d711a950060428b77280e0ddc06f82f5280202dc08f91ff110a4b1c9f7938396fe1d849c1540185ea44247969401039e4b1aa08c86310fe1522a07c30b00514fde9fb8b48a81b0b9c14582c68ee305c40b783070ffa1dc29f4c19f27d106ae0d481ab0051502e12f82a286ef129c1bb53e9873a4fa2a04c23925954d2e0d781eea55715249a18196a3db1cb439a8718931b1e4c456437786ee2864955808528123cbc5ab82f115ca47b458c48ef931a081c47751ed810a035c16682cf056609640428993131e14b40f891ed23f609cc9a5540996ee0ddc50c9407255602145bd82f705ea2d5c5728b19046e4bbc96683e506b22dfc9ae8b3f14f22d241e181730a6a021406b849b26a22d8c96380e110fe1de40cc81a703de149c5b848ef835a23bc158898d03d2052c163804b2635500e30d84748d031a043a34f2f846e193a1bbc4a506ed))) (q (q (ReplayFast.packedGroup 6 0xf3403382870b3653ee2e5889d106a0fe2a2fc36328be33a2a74d4e9006600b462254e997fe00e45e7545f99f209fc6fd8033183d0d8e1b18dfb06c6351c1b194cb28be53862f185e12a1d532e5118df2a8bf33e4511857f0c86180c452876d2a154f663c6878100f94ca696d8d3ea4df190c6d2c5a10b952f6e5ed88aa9b27030c4c6923299b353844524ccf8afe16843208cc98b964f643014bdb8f22538a5eac7e30f22526a1b1ca2319f20d8c13f950719ca1004417876d04fe53ea1b1ca2319f254241b18c1917d63014200882f0eda172c3218c1e86c72f54a458a232a12236c417876d06c5299617a82f714c90d8e67c8a232a1209241e583cd06c636949944363a97e0f2c1e38d9305120d8a5eaca2319f252fca838ce5199232d45ed85a111b620bc3b685cb0c8633a2511ccf907960f3497c828d0b660a4c1488287009e288c5ea8bdb197a31b4a65818d19b201fc5f9c7850f4605825eaca2319f20f2c1e692f905260a345ea8ccf0b2209446468cf914460f2c1e692f9199e2fcc2c8828d05262f542d98287009e1f2c5ff878729d1333e1e58cf9079a4be4146829314462f54667825497ab00eca658bd4999f288c67c83cb079a4be414987cb106a333c5ea803b08022ffa667c7cb106a236c67c8a23199e2fca669c13f02c12fce1e583cd25f20a445f98d8c999f0f2c1e685b3050e013ca7a8c8c94470f2c67c83cd25f20a4c1468a2319a6163c9378ccf17fd49be66980311446163c67c83cb079a16cc143804f04aa1f2c3e38787106a229c03e88db1a8e043c08c8c451bc2114c22b8dfb1bb237b4803c6f72465334e5118cf907960f342d98287009e4be4149828d28be33046628bdb196a1634a8a8401106e1e2403e926f0232334c2298457058633a466e90070dee496aa2fcbdb196a33142c69515080220dc3c4807d24de0464a8b8cd29447288c67c83cb079a16cc1438021002a4be4149828d198a2ffc6a3803104a21f2c3c88bff02d606f4a2f80d71889517e08795110181288e5118591079633e41e692f9051a0a4c667d5150eed288e1e58cf9079a4be414682932a2a16cc143804f17b633b4511926f144f517c03e4a23879633e41e692f9051a47bc65c85b3050e008400a8a23198207840b54a23879633e41e692f905260a345ed94bf19920a4465e8cb52a2a0f243a1821904120f1c1e89517090a334c09981191446289c1b484671962536c667551788a6115c6678cdd19d217842c486fd24b5545601f803317b5544e37e83a499b304f409f8cb929623362a88c0970132543e69094db1bb149be65a810f1861366e0198401256201f25f9c3cb079a4be4148829317e60a3465e803f0b2234fc2d98287009e49bc3c3807d0232109c6cd47e58bd61f94969550d806620dc41787890eda01fc1a892ec8fb71f6c20054f3805a53caa85d4bf1ba616846a395090b96190c6fd54df8d7a523a6c9cda71b261684a6f5509aa1237cc2c48e62aa1315fc2c18dfa84ff0a2c13f5507aa0e16142c18cc4aa0f37cc2c88ce4aa0b20143be5503839a058aa80c76d0b9153fe0a28766a9fb48fc0c854fba97e33242d08cb50b96192c2148cd2a9f3015c03f54f78d7a0212a7ac03b031a49f2a79c10f00f953c62b9869aa9df525c65e54ed8d7a094c9f085c8a9d7015ca74c18d00fd539e1e483cb1c02528c6ba54e581520af2a71c097017d53863b685caa9bf497469f4c05a97e0f2c1e6859b0b420a1c0338c04a9bb15ac14354db87920f34a6cc5f701660af2a6bc031111153569f085caa9a7178c2b054d18f4a058aa67c5eb087d533614492bca99700c40178c6ca7c74f8c40354c9827e19ac25c54c787960f1c1ad4da599ca0a246d254c590761daa4ecc9d9069e276a922c13d2489530e43087caa9831dd43e554bf87960f34a5ec5bd00e20a1aa59c099296552ee2d0840aa973190430154b7814617ac22054b5900e1eb40c854b38f961e4406154b187920f2ca57c1530d0a0c6aa56c8a70c0d52ae4538600a63f0d3c1a68161263e1a4aa54cb5505e22c5aa53c57f24d5529610482110a5a07aaa51c67f062952861cc8b4aa93f22bca4ec66d0d29526e04b80c2a933178c972549787960f1c1af5495906a100254eca9f153a0e6c556524582c2491444454938b42524602b8410a8ff00eca3f548f8b424bb2a46c677028a12e2a45c3cb078e4b6aa44ca75290f29cc2888a7a99f30f2c1e3835f25b633e2a42c8af0f91520e37581bd077552061e483cb062a0c4c2b3801904b951fe0b087a30f920952a3ec66d0d2551ee4578692a6674ccc2735479808a50a62cb825c84ff0f2c1e6806704fd4bd630994288947128c97a547787821b443e048039006207a9e5c75b045e0bdc9e55475807e00ec7c754738496092417446818d061a02381c6d10e054e36014931b271951c601d8250a8df1a5c34c92e6a8db486c17682b504ea15eaa35c2070fb151a60759402a8cf1cb439e865ca8cb1a8c0ba84e6a84b08c407094250a91518e018858f24fb01fc93e8254a8c30154019807f28bf4ac41fd545d8d4605d43aa822d03221ea43d587ad10c6220c46884e70a921b1420184890b8210baa2dc1b90dd214229b3c74f26cd03be07680ef00514e969d283d6a8b3067c3688378a8af0ebc9795455875e1c62a29c6b3069151463a785110a8d) (ReplayFast.packedGroup 6 0x123c9c3d38707ad4dde3ac8491258e2e8e9bb86528edf1e3c3b74b938a7a14fc5d08ba309162e4a9c3d387104954fe2d180552a7b0b4c136553b829a1312a9cc53d026e04fc09e8c55187e1a1426247738ee620caa9bc14b25b134c6336813d080220b441b8833026a1e9c698553587ee4ad2658c5cb196201f2a99cc4d263a30d2a98c583272d54be37481b907254f7e3a886cf27bd54ae2f092e58b12549a529c6750da20c22526ca4d14a6293a945c8e30b95099602f826c82f316cc7344061812e090c91492e5055a0fc442c8767097612e40bc80e704ca1024945881100c154a62ad84ba90c321843ff552386fe0cdc18955198392493aa87c6dd0a09491e9238254a9df15fc60294e7a7c20952a70c099017d050e1f8814329a302543b354958b460154136531f81324c7aa45c5a100ae103a98fc5e1087d39be92a81c9118a1e949274e69866e0a126f6c5a32859373e19b83169b831e9c0b04dab856e06d41c64da784da0bf43fa87d29a6f4db42004d31915e34a618488b91a3f0e7434a4c6da7aa31b23e8cc6d27aa31b40f38c451aea09fc64687d1063e525c6c647d1827a00ec6158e010fa236c4128813d0f861f2c09a87a5060e058c33b81cd1bce13346f647d1807604f413f8d1f0fa130ae2c7866d04aa0c1c09a87c28fa330ac3e182550a9e152c18387d104d530ae90381351855347e16194e099db0f543bc881e99bb051466e4ce98b2200fc12a4cdd8cee12ea660c011061132c617a826c99471644644c03f080132162f18606970720a44694ab397062e142898ab284c709fc120873b0e660f2c1e686890df21c5458d926d04c62d02400c30910021efa63ac589007a496a636d48b29dd0166120809b00b2004a633c3c907960f1c59a8b3707322a6a630c40118834ac403f4c378ef620da618c42d053d30ae1358c258aaa0c1a348c307292a1ffa0f3d4e71cde1a440f38c3097f31d9c3ce41e7a96233141e483cb079a0f1c1899423062a009463685730cfe0af46768cb117f230ac1dd81e7184a337437b8ce8985733b46628c6d0dd6309667485e3183f548c455860697f30f242b983cd057a32c413f8cc117f20b4c65a4bf987920f341e38b0b161a136c1cd8399163614bc54b46919cde09fc12083c907960f34a8f8c1f06260c54a4080250cce15cc15e86912a32319c69b83eb058a178c6e78d6905a62f3c6d58295052e30946988e68979f0f341e395288d230f241e58313062a15cc1e68025057a199c09b8c1f2a3e545c737827f179e2fe434882c5188a30dc61d82d318551a46a8b951f183e0f2c1e483150ae60f341898025057a2f3c5fc8667026e39bca58873b0e661c543488d211a52318468f469184fe178c34886f91b6230ac1698d42985700f41e583cd078e2c2498f8b0c8d2309fc12083cb079a0f1c58d8b5916822664131834f0ac222fc3484bf984fe1cec39983cd185631d416287151912310463d4bcf87920f2c18983150ae60f3401282bd2902307ca8f951704fe1cec3a18733179e30ac6428c75058a0a5c38a8c8918f6328c32e86f905a6190c5994bcf87920f2c18983150ae60f3401282bd0cce04dca408c1f2a3e39bca58827f0e761ccc5e78c451a420b1438a8db11882351a5e7c27f0e761ccc1e68bcf058a1c545fc8d571b8234a4620c2d30df22c6a5e7c3eb04fe09046208c37052a0a5c2f18bcf1a62316a5fcc3eb04fe090439d87330e2a31846c48d1f052a0a5c2f18bf91b8e34c647685a326b5318601e83c9078e1be492a8b4b16b223141cc94d0983f37ec6308c1f1b4e09fc1e483cb079a0f1c18a85732a1e0b146988dc92a56359260fc3eb04fe0f241e58315290215cc14a82972a1e307c7318d651a62015447685a305a620b4a96d20704d954ae169952987a22c32a8dc18d07fd39be737858d0b0e37ea737c3c9079654642c494a31cdd539e180951b0b22163ca73551ba72e546aa93c40124b2180aa92c05524f9548e41a9252aa4301546cd551f87920f2ca51551baa2e3114a8d8c8caa3b178c303839d25a5546e01d8d4704aa1f1c453951b1a420b0ca878db11bf6176c6f0c6070dfa37b422b945f0c92378292ac66b24a9546e13f8d47007652c46f382550f9222bc3e587a50f862164914813f04820b4c3fc8dd92a3219ac92786950976145422a8decaa330c04a73551787920f2ca11551585a60beaa87c3c9079a5392a85c6bd0d25542641b95078f9a2222a70cd2105a6351aa6dc5e323c1532e04c84eb088152fe2d080570b9601f4247840ea8bf094c60cd2790c0530162d08a238c82172a286c07d25f6172a13fcc1904fe288c2c2850d1a8e301412a4cf98c96172a286cc1904fe288c2c2825504fe288c2c2850c99931f341294c19944609fc01f858504a6351c13f803f180b1f1c453827f144616146fd94e124d5288e602827f144600fc6f94c05944609fc12887cb106a3014511827f049e541a602c4011be52f96018825486c7178c2f08d2d29b638b213fccf904fe0d8ca74945f06c6288c67c95092a1652fc0198589183230141608beb17ca190c2f18cc8a97f54245118cf9297e532ca878453085d543e67c94bf1bb2374ca2f85e10b42351c2bf86431991489e2338009244e4882a85d50906c65454662550999f209fe13f8cc519f209fc65a945f14463394321857f0796)) (q (ReplayFast.packedGroup 6 0x4c62f803907f6004c2358e59194e37dc62f8039106e1e4c02e80c31a5e0264934446b89ae0182204c4091bee004c62f803900c206f42358ca709a24b64728814b1b060fec249d36d19b911ae0098c5f00c2072c235440980c211ac6fb801318be00e420483fb106e1e4c04c806109d639442688ca70396030a204ce3100c21024235c4d31cb110260098c5f2abe34bc04b8df700720fec41b87931cce16242f180c30a2a496a02ec01318be37dc01c81cb29350166a4d8b772585004e03084d31cb2132472880591c86114c71884eb00b2390c2298e31291201842648e511bee135c653803d09a639641fd882d10b204fc25d855f07d620dc02e8409080e004c339854f0ab62a045e585330142399c234c831114e20cc43d84690a36146411086f508dd11a6116920308dd102603084c91ca237dc26b8ca7007a0fec4168859027e12ec2ad80591c8648b421d84531c6101666fb806109ae329c01e84d31cb20fec4168859245a1324728813f00b2102471884eb08ce12ec2ad843a881337dc03084d7194e00f42698e5907f601644178855105a216441b8a8100ba05d42648e51027e0fac5e585332abe34bc121846908d6155420484050976004c277809b0f7208b4114849488d711a46fb853d1cce1624aaf8d2f0bc6090c3a084890e62196c03084c91ca2017426b8ca7007a134c72c83fb00b21374419887b105a2a040ba813f07d61a245e585330a7e2e4c2b0867308d6124c28d8b970442070c07487b8892714cc29e853f0a821f0446586bf175a122c5cd446b8a7a14fc23585a488d337dc29e8e670b12557c69785e304861d0424487310cb601842648e5100ba135c653803d09a639641fd805909ba20bc42a883310f620b442c813f07d62f2c299853f08d22e4c2b086730926150473688a10b4b18dc5cc44938a6614f428c8ba90dea18dc450446989ba15542d28405097613b445085410c8a124a02cc837105a2a0402e817500c2134c72c84c91ca214fc70c931d1a22090423484eb172638c4355805910d6139a234c53f1c324c746888241106621ec4168859245a20dc540805d02ea37dc03084d7194e00f42698e590992394409f83eb179614cc25d855b0ce619bc273886b10d20164718843b088203a423480a111221ee42a082210a35016629f931d1a220904540805d02ea37dc03084d7194e00f42648e51027e0fac5e585332abe34bc2118059183a062402a87b9013e004a5c9c05d00c2134c72c84c91ca237dc1f584eb095a38c4aaf8d2f1cce178c2c4856080bb37dc03084d7194e00f42698e590992394409f83eb0d122a045e587410e6214cc29e853f27d638c4aaf80ab08a634bc733844f1c86196c961856b172620b441b84ef09da20e442c84b90aaa19bc02e8e19263a4afc688806900b230740c6818903061ee446986c30109017629984110816017402d846b295a2e9c5d286452ae71afcab3c8cd111952b611687b91cd94fae6fb806109ae329c01e84d31cb21324728813f09d612dc42f954ea4d3557c7184e6d88d61504450440f80be16b4207406180c237da460c5e3295a2302030ce6d00c200f465384cb1ca219ac2c684d51cb20fe441988af24d2399a2f2c3e506c90186736858d080220cc45793eb0cd61a4c73693eb2ace055c255957300c2136a239c22d05af1d542a2809d94b61b12030c50f150219ac2c68401105a216409f84b90d4605d441988af106e1e9c9168135105e0fac5e58533249e1a5411081a10d9e1d2c23986c5031a0d4460e83070852108c7218e19013a38c427e955f08aa21d440e8d2f1cce317c3dc889105ae179c37c863700c211b430e409d8a7e119c04e924b16bd027604e805b087e1574009447383422344465881d04021f0446a809d08e6179421f55679cda4fac335858d080220cc4578ca70d2a55dc37b8e66a7d755cc736858d080220cc457882d026a20dc5408bcb0a6614f472883f7256a360cab388718cda1e9c2c683eb117204f434a8693044206845298309060e145427d839d02e621c443a8805102e1ee4a23805927d555ce736858d080220cc45788370f4e20b409a83eb15022f2c29e95731ca20fdc95a8d83048a19b42638e590996329c45c813d0d2608840e1830702f6145c34a417b8a6614f429f8ba1172e05eca2580e92af3219c3be55739cda1634200882d10b219ac25d813f194e55ccabbc4d51cb155d60ba822d0e9e4d142a255739cda16342008833115e19ac733858d24d155c642092c2aadf1bf4303556d80d24afa921d243088155ae466877caad3555c0b055678996329aab2c57309892cb61798b2caac7162492d5561915620d41fe555f8a7a14fcaaec0b30bee113aaadc14b2ab319fc18c55578f46553e41983faaa8f00d409f83f12a8e0ff2237c4df09ba11c423793009503553c54055559b8220da074c0e501d21d9aaa0c2f72a81554e54284daa913106c70c4a858a7a54d2541c3e506bd2a06aa987390e621c4c72c853d291129365268a851502145c5414a858a26145454255539cb2082c109853d14ea29cc2898a4509ae132465381eb03da37dc72882c5027e0ffc733858b19cd554633f869aaa9f37dc26a84c709a6329c7288e6d2a9b04fcaa5c58d07fd1836075860caa932e8c2a355478fce0572aa2c7410e621972aa1c78f0f0555063ad8611045e) (q (ReplayFast.packedGroup 6 0xf4200882d026a04f4183944707fd2b7e144853d0d9e2b7a5e3c53f178e4c745de51e18a961dda6fbc54b0b8237da736d48504a9399e681828f00ce39a272cc7810f3d391e01d81609b7336e498e8cfc9bef2cb49cb8ba6972735e498e8cf6830b168c2d08cfb1bee2a140c28e191726360c09f8e469b0714fc685931d1c212e4e2e08d83171506162d185a119f6152c2aa8d83172639640c286450d7a4c9c35541859bee16846c18b930b4633ec3558a850b42108c7088e59027e2f1c2cf854b0aaa155c2ac853308020ffc41688370316061442c87a7097612e40b184e7034221ac3dc80e90abf14fc5af84d30a26157a72cc03d0d5537de2d185a119f6166c10b873f068a360c5c98e591a0637dc01d802f174e39b46044df78b46168467d8d831726396468182170e7e0d142cd8df7174e399c736c28b2605399e6c18b930b42168c67d8e591af204f470c8e478a96391a72cc5a30a9614fc98e842319ee2f8c09e8e47831a0ffc3554e198a7e302498e8be29b07135c6c14df78a9609543e588350d56152c2004d838b82055c5c88ba70b46168467d854b0aaa191435e86ab007e4c9a67dc53f1b2e4c7467d4d2f8a7e54ca67cc7c504a9339e1479302993b481c3bf4ba78a7e2e9a64bc24305a61fe2645c0312a4931e626b8b8a989b049c9874c3f866e0c525e6c58519f12ebe32085fe975b14f429f8b998156113a5c5cb2d18de004ca988c90965b004c5968b8b17222e4c64885831956115422b8c971936190466c9266972f086c1058132972313545964b8b965a179c26a8c2e824708c40914b33848615fca694b2d8bce004c39c8731042614fc5998b2d0dd61c4c38c8597057e0b14a2b8c3918ca30f4aad85e30afe190c61f860111462294903876d1716310c5c88c35263a49bc6264b918b460b4c18f826a971715fc16294cd24be30d2596cb330bce2cb426b8b8b18d639cc73086fd058a37425c5cb8b0dee1bec63282c51b992e2e62c8e5f0df20b146e24b2d9666179c00987410e6219745c88b2d172e397c3218b7c965b1d0410d8731041614f45d7864318ca0b1416083e524362cb45c54b97972214f45be86430c9631945d68e47058a0b042298dcd1a6a38d45cb824307de0fdc95a85a51b0a37fc33383690b061f925c8c53d187a359c6af82c5058215fc6a28d191732354422980d7172235525ccc5e32466028c4519229245a4b4c220836909d634f45428d5a972f38d42758e5497231904561cdf715852cce6508cab0bce30bc00987410e72086c398820b058a0b040698c8b0e3231fc90d865d07ca1bf43218b9116660bc452045e79732557c00985e70afe2f345c98c790486178c5cb84c709a632746568c9107e239625cbcbcd0bce2e64aaf8c7900262e4c2bf84311942324401c8b9713252f362f38d831732557c0098bcd1966339c6708cc71ca233c401c85e3012e15fc92d84010ed220b441b836710b21e4caad80c31976145466e84d119b5339eaaf8cb30bc615fc6638039080220c445384512972335a5e6cb990bce13545e648e391c64bb25e6c0132abe2f346738d25007215fc29f8401105e1db44c9948f0b46349c98e8cf299cf090c009857f2abe132c6738e6d1cce37ac1f88e19114634bc6a54e678026132c6738e6d0afe399c33384d71cae19dc3b48d8706ce0172736c0130b46168426b86449ccf0fac2f182431a71339e2f182430afe339c1f58e510abe393472cc66b1a734d6c1fe4ce78bc6090c2bf8deb0d56339c6f84bcd802615fcaaf84cb09ae2f346928deb0d5637c470282430bc6339e1f886f70cd649b25e6c57f2abe10c401c8401106e20c43c988a7179a34ac69c853d0a7e47842ed844f0122009406181bd25b12f3601c8e5919ce2e5e2f18097007215fc299853d0a7e496c5e684010dea1bc434f882d106e20c49148793114e5264156949b29c652e430183c10a2a145c06f8635172e4ecca014ce799ce398272cc03909963944726866b179939461f5956129b5339e2f1857f24b62f34375866724992f362f182430afe0fac200882d1062158445385c30c052dfe2f18cce8bcf004c2f385831bfd179e2f380391bfd179e0098b9919ce179c65545e98cd61a4a2f3c4d71ce637fc417876d105a132c72a83f12abe34d404b8243175a2f3405b85330cd615842f385e90b9a172c3a986b709aa1ca423188b7085212246118b7f0ca12eb629f85a30b422eb2721c055242d38c641b879329c538662f192290ac2526433b866b06ce35dcaad8e049bef2ebc2898bb29b0700dc00985851bee20dc2008d829bef00dca8380129b07352c5cc955f002631cc3e388a70f9620d401b8585080234be6ff8d250bc649aa673c4011bfd329e0a5816a98e700dc4444c5f88ce103a5bfc583021e2dfa5ccd3f309aa2e6260ed501105d2f2e321952a975b387498e8d12974f168c2d08ba5995e4c746664b9b84661d741eb929126312e665cc8c9089671d9c2598560973332ac64b8013007254ac3218c7e972714fc2d185a118e64c7464a4b7190821002540d40508e91aae29f85a30b4219be680931d1bad191629f8d15263a38822d2c53d2a75157e29f85a30b421506686931d1c2911ae29f931d1a1a107c02a8c16881300e4061879316e101862758cdc80bb052c18c40139bee004c9ea8ce68027018426984091bee) (ReplayFast.packedGroup 6 0xf420088370f9a0954675455f814206142c1800f0b822cb401e8401106e1e24024817b0aae308ca758da882f7165c2af40a1801e05ec05085718b2e01242afc28904b911a62b085db1759071e3aa939282f706142c180e50b820284596803d080220dc41787890eda172c60286431aaa3504a75842917dd02862c180e50b82135c5c5803d080220dc41787cd0eda172c3218255196d003e2e0800f1716179c61a8b2d195e132c6858585047e06141f680e5014234543358d010abe10044168561174e344a050c5c118f2003e689817b1a16061468085c10abe160c200882d014234342698d150cd6071c68288370f4e20e41f680e50bc22ccc2b08cf3001e08fc4648caf08ce341c22b8c352a320afc67e41c7830a0fb4072955f19e62ccc68940a182f6055c28784db030a34042e0855f0b06100441888a7106e1e9c4168859245a05ec6858571177a14cc4038d0509d612dc25d855b0ce6110421d80a11a2611a40ae81c708de18fc37a85fe900f05ec68585c11a02157c2c18401105a48b442c88370f26201c41888a708a62eb46838d130bb615942b986410bfe1bac34d48078ae230d40e58871100e3412438c4eb2a52532a403d55f293633ca0bdcd01030a0fb42e085830abe100441988af106e1e9c41681350a7a0fdc95a8cf7048a12ac2b88bbd0a66131c2648d0d1a2a19b40bd45718a7a04fc09e8d0b2a6a33da2afc03d007e2cb4657455980021002175c3370e8a086c17544e78ace0972198cda3182e070e01794ea830b06142c1866e830b06146c184c9030a360c29f8331263a19bc1f585591c3223b441988af106e20b42e0880714a62cb401781c3098e34320c2c1850ab238644038a530b822cb433783eb11da20dc3d3853f06624c742b8802f02c6134c2af8d0c830b14fc198931d07e619bc1f585591c3223b44178855106622bc41b87a7105a21642e0880714a62cb42b8802f178e14cc32281c315be12e425d88710312060c993924f0d761adc0d0818509ce106c43588631a0e1ee443f863b0212151424c48718cde17044038a53165a15c41ff43318cde0fac2ac8e1911da20cc4578837105a17044038a53165a15c40178ba5038638542638d8310e20cc41ff8d030ab238642e0880714a62cb40c68cfb18570a245c9c33706c121c61f588ed105a216409a951b07fe060c5c941c38c8a1e9c09a866f07d615c40ab8bc70a6614f428784db07ee12ac95a8adf066209140bdc8b9264e0ffc34a83070386071c438851702f52e96681866f07d6156470c88ed106e1e9c41685c1100e294c596802f01ca165c2648d8309a638545d2818d19f60a2412e801718560d8419b83309857216429e853f048a19dc03085611c12176c2274ba58ae205742afc1cd0396157c1628d2e94a714fc5d2488d8062161492e9507113d201e4038d8307e2156470c80310cde54244764807900e132432248078a7a0fdc95a8331189a156470c94d70f9222bc018857118561f143b687c3026a19b42c28bc701ca14cc29f86930d2a491440386bb0d6e511c529931d100a3534446863d0b9531362e084cb17152e9e2ed85e1175a3412337c53f0cdd2e4e33b83070972513c35793328ae304fc09e85711b061a1419848078ab23864018858504aa1f2c41a84011a01157e29f8db88ab315642af88071999157e2ac855e85d70dfc17545718a7a04dc09f84c51b05156629f931d083e341c2ac864b19e9156629f931d1a0217042ac8b8b0b0600f4200882f0eda03942e545598ab217040ab8c788ab315642b7864515be108c2b84adf8a7a19ac3368d83256a0cc22b8c55f199a08fc68180670c8a16042ac85710ade15b42b580e50b822b7c5c985e7171634bc02185a5175a360c70483f10ac217ac69380a90052052c5d383309727157c666803b08522e4a56fc7c30b02095401f8dd68abf340c2ac856305164e7a2acd56d1a06157c198855919f62b7c666855729ee191256fd56d100d157eab68d0300ce03943a0821b042e1cfc180855f068a0a14143828b199a486c2c28adf0c8a13246c18677174f0914aaf8e0907de094c3e185610bc2387256fd4f719f5157eab68d0319ce0a3c9df855f100e333468185570c8a1604681866d15be1ffc41a933f1bad2e4e6a680e50d563832403c585272e375a355c58529ce2f322afcd03051e03943a0821b0b82179c5968b8b1a5e333462685851a9a486c706955f179a38747048899114e499a2acd56d1ccd155e1459478866314fc5c940e581ca1aaa0c2c13f0972058425d86930d2a05d435d86cf257503966fb803d0b42168c0c2834b178e167c2a585550aae15642cd85330a7e0cc43228401105a20dc42c87a7174e4c7495f8423009e38644038cf7150a360c09f84bb09720ffc0b18767034205d427381890abe0394abc4ba79bee00f42a581850b42168c1988645080220dc3e6882d026a0d2c2cf85550b36340c56f8ce71c32201c6bc867f062e0084142825505122e9a403c03d080220b442c8135027a0ffc1838183066a201c26488691b06139c25c4adf863a0cdc6bc813d060d0cc66fb803d23c22e9c2d085a3030a167c2ce854b0aaa166c99386bb0662340c95f842308364a5c0278e191b36046467a4331807a100441988af0d2a4c9c1a58bc70a6614fc98e828915be223440292031af20cc419b8ad4a407))))) (q (q (q (ReplayFast.packedGroup 6 0x65491f86c0ab1f2254ac6d20704c954b6a9687c2ab1711548da54aba9561f1aac4c5e30c0633e645188ad24521f3491282548703480408e42658b5a09920fac1510701065e3f98cf88327065c0fa8192ab0f06743ba5585900a0cca0ecc5171c324a8c0ec558396c2285c2468b74a7a31d5c9e85581810a275c1a88a08aaff021459e835114ed27d64fc89f52afb122c4fb557ba2f645cc3219170a7a308ac9e855798dd61a52a8cc06f2a31536e07a94daaaef4c74217556d8b4652543e785ca90071d5c115880297070f4c5c186c487030e0418c55678c8646e27f7d5670c9619247f755679fc6190c7f0556189a6118aaadc6a502e64c02a9dc06700ca0d22a99c755045a1522a94c78929f1549661b9266aa3749649615283a41609b241fc7d7107e4a0aa8cc33b0509541ea8c86492a0d5466839864b20c9542e0199562a7cb08cc9f255078c86418a401d44710060f4aa77c1191b351a46336813d0d2153ae07488bea9cf08ac9f254db81520b9aa69d3450a91532e1d58318a97f48a43fc54b9821e366aa56d319252221ca9f2c75d27ca21ca97dd2fb00f9522611c83e6a90b168c4c9546d80ae366a9a9c6d726a5517e2958712813b02742a4545984e20d1aa2bc83707f951363c894e0a8871e3c3e940c58d4a1b12060c0c500060302a1aca5b0a915096ab386c4a82303c4173464d910a22dc32642e585ca18c25fccbf902c55036101820f0255327664e807ca81308d40f4540582ea4f72a01c553294d4fee2d185cb112a22749038835000e10029fac66d027a0c229f7c03925174a2c20053eb8b464e329e6c5a30b954ece00880c2a72704f444648cb91961b029c6c03326ff36e4658c055105a20dc41792070f121db4658534f8ace158c19b8e6900420c6a4c9c58313254cd62c5945ea667160ca8d47e587de1f92993d47327194c3e973946ca55714e49a747b3845a4aaa13dc22d0f6503e607c827aa5d70bd49fd44798bde11e293ac57724e94afe2c0950a944715fc5114e6f8b0e39ba95dc57f297149762bf925ca56b1444a215297891a5092937c227289949ae11793cc99ef054467b491f844e247a5e3c231178d2e962898ba4a4d300ec12a52678b064cfa92fc0352a31496e01c8400980b15fc60252478afe499a922c2f7286948ce11793f4a3c308c499a50ab8eaa2962682c17f1a09399e1ce945887ab08941ea4e19844e4fba068c52701a10ff61f583fc8ff3090c3fc48738eba21ca5c8c1571721128e07984a28a5314f42944d11801e3442704c203041e04c26fbc5a10b4642aa6dcc58311b5360e04b85e3055935f62c684009aab112407b84809a8316bc2d887469a5f08dca0643338d4a0cca693c1af0a11343639e87370d0e39fa683c5ef089d341613b83469a07168c1364cfd85324dfa67bc213042233d6340831899e708ac0c8491f8a26151248ec91d123e15ea626c225045e08ac4e8485d90f2217261ac399154d2fce1da94088c4f189c2bd4bc785ea037c248942f258d2bb63ae8aec88ef0384247861108ed2ef639787370e252e9e3089376974b06845494adf84621234a284a93844e075a547c755287d23b6445882925192236336830690c71d5411694112895201e09f813d1af9157e29e867d09890cc609f947e85d700ec92340a1814237fc05082eb198e0cc42af8de48ce710a4601455f81ca10a4601888d1a950cc62e08c7901420bac6638185007653ba175c5c1165a0284264800f030a37ac09f8557180600bc1758d91031a2fcca7542eb965a155c601874104361cc4105817b05120124624833105d60afc6a5812b0cba486c97543319892055c10582131b6a07a40e48a888143170463c83310abe02842c1803d027e100441b87a70f9a0954339816289eb10a4231433189ea0d2c2af80a1030a160c00785c1165a155c01e813f080220dc3d3878929d62f4c26983310deb072c0b1467389a619ca175c2eb0e8a1d0410d82170e7e05ec00a82bf076a486c926856d250119ce61981cb19c10bae33f8337062e0c5401082ea89eb54c405081850b06003c2e084f51866310c5968557051200f45e98401105a20dc41788390f121db437a44f58abe061400784f5197e19cc2ab8bf48ce703942c185c10bce00d4200882f0eda17342e58753106e1e244168859245a20e409f868900ea015ca4594bf0822366c308943f01c2134c468833110a221c423a44f5830a03942c185c10bce00d4200882f0eda17342e58753106e1e2441688591072157c09f80a10d12003c29988071776218c5ef8057291653e42088d9b0c22060c0c484dd287e038446588d30f721f0427a86730975218e0ab820b042614fc147842909a6335c67081eb03962a3c2458a92900f061407285830b82179c01a8401105e1db42e685cb0ea620dc3c98789105a216491688390abe04fc0ab80a1001e082c109853f0aae0a2437a84d3182e07ac0e58871151e2a4c06286110916509237ac0e50b9a172c3a9868900ae53e4a5f8411031250fc46888870a922b822afc0a1030a160c2648689001e03942e08c550bce00d4200882d106e20bc41c87890f9a1db42af85cd0b961d4c6398cdb0aae305402b94f90822512ca1f85ff90c6232a2afc5c10bce00d40c28583080220dc3e68789001e00d4a758c1504aa155c66d40a18b8231e42af80a10b06) (ReplayFast.packedGroup 6 0x57cc1158225149d2c7e15883af05912ac636781a10a2a13ea528cab1069a2942532c14d0d0d28ee70c929927d128b63aa9435151d02b63a187410be20af4b0080ad0439042e356810a943f3cf40878ecc940f017c13740c58b82031246cc175247e50fa085c72f021634bc51d810b2c0a1cbc6978a0682175814397873d021628b41ac83e107ce0e9c1da821f040a0d141808a1f11b22a5c17a8aa891b3021446c8b7d16ea2d1c4c3898b0c321ffa46cc2f51636299c46c8b0a943f278c0428a0b1436285446cce6725321ffe3a592ae821758140858a2d074e0ed43ff8085143e236459e82f51611236646c817307862aa458b8b4716fa037c0cf874b16ea280628b924a91b30d445338491163d1ffe4eb8a09142e182c0429581142a1eb44f187ff1435150e46c93e882171cbc085834b07c24b6a085ca0114ce280450f8a0104620214b02873714ca042c2a14b1f846256a443f8535163e2cf45548b17168e0f0c0b980df2821150e11895a911062334402887f0e5e0f9410187550a6a1cdc58f8b3d15522c5c1e186a502e650f49c580df0d82534c08783010ef21a241c881c11452150a532ca3b1403581450a80852c0a56045008a068217124408581190eaa2c92500ca6513ad277e50089de96631e9c44f49e5845608844f24b2f88ae197a595c2330a912ca612d82a4964f1cdc39782c50e292c9629a8b17167a560c55483c502e60654ae787a916de1de428f844528912c7e11895a911062334402887f0eaa14d417a895912aa2a5c58483c302e61eb49f1938b018a534c083807700f2525409e87792b0e1f5a532c72f1a5e1cdc30589e31412285c3d687ff0f2e286a500ca0105ee2992516d605144328ec5034797876a14ac3cb43818702151a2a1c7550a862df45a393831551150e17a8491152e2c2c2a18b1a943f298c17a8a76813b1d54351809c943b0214506835313ad280658f8b808eaf1a941a787568a87145c2a149df943a280450f49d993be27641a983511439277e51689df069a288258fc2f5163d2c861da879694ff286c1cf89e294cf2c5417a8b7494cb0bc45904a0185e62802503ca0713fd28eea548a3785ee0bd45864a07940e285a514c7370e5e4a3a503c2f31419280e51b8a29140528165038a04946f28dc17a82f11711281e50382f714fd28de59282f7165528165028a3a945328a41798a36940f2e341788b2e93b7276c5038b8f05e22cc2503ca071651276eb098a3e93ab299c53289db05e6275253fc2f5164d299e53f89dd05e2299a502ca0505e628aab09ca071459584616483e50152080cafd560f87ce58361028346a157192c855560b839e27aa926c67d249958269f08252a66b178499a4a4794920d3c5234543833e150ab03c4a908b958160468ef89633145c58c43d38eb60f4ab01c29505160d1ab00c0af2be14d4e1e09352abff465c32191949df3129caf24ef19de2192c3218ef29de33bc43248ef8abfb19fc18b55db81e612025c1d5db16a91d5e3ab8b82a707067c9c155fb8e6e0b0c1c895f0abf31624a9055f78b42497293fc03124fe0942afac58928d957ce1198227045a2922af8c5f1057957be11a80cf025557b6011801f002a09dc8fe8072a4eb341493a55bd92e202141a98918956b0814ade4a7d94fa088455a55eb84b61662af4c24b048e0b2aaf3c7370e5e148438c55e581a604baaf1c2cd07220af20ecc22703b12ef634c8bbcabc31a8c59c55df8b12366aaeeca97073e2c6aaedcaa907322d1aaecc3950775029e33f924c814b029c052821c8987130c28455d789a6131c68655d5841e0e5246cc8d90e05574e2c18d9aaba3068410053538a6a4d4c48f55cf8a26068492555cd86a22c229c1c517270649baae5d2a303a153f6351817529fa1b1252dc35114b5572628784daab8f0d841f3542b84960924126942aab8b214441355c3846212342a455858ada15cc3185411833e1de2942c7430e6e1d0439e8e7f250a092c126941082ff0d141a1817f0505517e39b872f28bd1df6ac2877cab7b08540995411ab7a0d2252dc22d2b52296ca0855c1902a0de2a08c75528214a7e94f8458ab7f4d0c2a255bd841a0e52addc4bd088a14123ffc22d0a6a1a940b983c30ea6145c2a2888310fe1eac40294770f82064419994470d960564017830900aa01f43c387feab73011c0b5559f8d12567aadbc249049a0d0a2d7c5af0bb15006733839d033e5002313c62b0c4d4dce1398072919f0d649b98271119d50469f1943d11c2031238fc6d7034e13ea363c24b04925042361c6c70e3e1b0aadac0ff04392a4e292850a8a872a4c2a15345845a05cc9a255b38a5a118a58ccb190e05539e1a994e6ab6305d4ad7c74f27b956b62cb91c68edf1dbc06155aba9fa1b02ad4c7550a91569e012802101fd4d169a28542ab4b01d41505311a622151a549d2a31525568e7ab86bd1eb550865ba943d16791eb60b98753287a510432587ad11a20312357c3c30d5e5084a275277a4ee0652ad0c517073e52b2acfc15709b54e2e0b983328ed701f43c0876a90e71d749c58872ab3b1d549f1c22d27c5566e3ac8548ab3305cc0c8559784e20d7a9f1d3e3288d563eac78da4a5f74bec6d240cd819a47f2acac6a506a21b129ced39d032148fe91f8194a2f31bf437c9178ab271bb43e0520b85a6099490587f8ab23)) (q (ReplayFast.packedGroup 6 0x53646ec8dfb0bc20fbc13082639c2a380433682629c2b37ec6a387430e660f1c9a48cfd052a37cc32e8d8d0c862abe1e88b5484c336c41e683c929b237646fd8dc5188a54442f083ef1a8e09fc120820904220f2c1e38c8d03d200d409e81c929c21e2c3c98767115a098430182f3155d37c66fd85870afe38046f9951f1aea33f46f0c3cd079253646ec8dc5188a54441f7827f04822ffca74805529c21e2c3b38145027a379c2688c8c9b8b351c1608cc5058636c46fd858b04a61f1c45383cd079253646ec85e11bc1368e64681e903922a5a6bfc27f052a0a5c5ff94951be5357e012801702d534ae1b48b0a99c30c7c6c64ca1884a374a62ccd2104fe2ea4b234c1787a236325d4c27f05a63482331cba91e020734794454187f24c9495f43078b460c7c2e68895240e04d4137800d060d11ae23585410026357c32587410e621224331965119c22e4439c820b0426305c16082c51b8a0e4c1f281ed1705305e235848908c515062a08e5e8bd72ddc1fd45419be211ac2c4854118b2357c32485eb1062229cb288ce10582498c69545eb9be21624b288ce111b633f460b454188d6122405b846288d738fc6f885410026160cb288ce1165a00f42008831114e20dc3c9882d194238ac2f58c591afe34ac051846a9aff59441608ce08bd737c42a080130b0659446708b2d007a100441688370f2620c44538ca127e511ae6f8965119c21504596803d1afe004c072858307d6090c2f587670ac211ac7268e151cc2017c0504ca1a45237c4b288ce10a822cb401e80130b06557c2298d2b18b2397c6c194e324c60bd46af4a378486025c3b345419cbe59347158df12ca2338467e8c17006616542c485e111b620dc4188789114e28dc650854104ba012423045418a825944670829700fe06346d14a378b1259446708cfd182e15042ca874104361cc410592bd051a0a5c3018d9b05da357c1f38a36ac9b37c4b288ce119fa305c019955f08a634ac62c8e5f012e1624b26964ea5f7043c97d5651a7aa37c2b27cb7b11b559360878d5e8a8314fc02a80570a81592e92d9325251d39b62c78e6d251d35fe09f813d1afd3936336866b1aff35fc5428e4cac9319ac25d5647ac8e15342a59283a5060ab2b23c2552a5a1f0c2a99229055954b6a968254a6cf145c1139366ac8b27e494883d6ac8708141f3486590de2192b20c3cd0c5a1d1a5d0cba1107958de0db96368c9f0ecc327563f84720f7a5d0d63f0a6a14e429b8ba1091250c2b1fc5390a6a14dc28f8ba0ac7b19ec33e8d26ac7706e4374839081a31ba406856399146498ab16c3f52c5958de0d98028ac6b112c2928458a7cf4a9c9f3562d888e15ea9e2c1b927891b96290950e8dc31b84372857aac4f163c37d928e972b00cc2c69634887b14ec29b843c96e300e45b8962c888714ec29b80a30bd6110a2e3c43b2c4e58c22aac5550b8d21162a98bcc907b14ec29c8535172910f641e8839108a20b421e8003080158b629d85372c59314e2678c52ac6b10049b696338a6e14e433584b490bb14dc29c866b2c62217425a56318a6e14d4b18562f8a6e14e4335962f258558c637b8518ac5f4db425a443b8a7614dc2f0843aa97714ec29c94baac5b026421e562ba6da58a629b8539027e12dab13d22d10ed589602b840c90af215c3e35623a452027c15781a30ecd19de33b8306ac0314c4b0056218ec20f82220c5e1088154362d18055105a5434903942cac3f145c1cf91e0a77f1d642a34873a73e158c9df477d8922123c5af413b846621ca09cc13b027204f43be561d8d020c52b0dcc730f8e1fd417d4197832e0beab0cc4992b77215c41853a58cf619e43a3537b8dc256ea9b8c0eb26e14a36308848f0ca12bd61178af496631a8c3624af5a74a04821ebc2f707ad2b465988162959b4dec1eb49f98eb208c4248854881070d4c946408181060004040451da4a621e428e49ed93da2b444fc82f115e916e62dc874693db2b3417b82f313d92b3656682f513e5585ea3980292636019c17642ef84920bbab0ac22f1179584e1fa8460ac0b4e9408f560187721c6aaf9c52f0e35561e39b872b0cb955262e785d325415426295871aa99f478c88454c18e6e1cac33043318c1a51a442887ec8143028400941658b220cc20afc165000a057a128d4c104a14bee02b86430afe4beaa54c759044e55225d4c1cb039e3e72577ca8d15f20e745774abf97522ecc28a8abea893160c92d52558b0e4952737c0351cdd0b962f882e4a55f164495749e5845227929c5c35127154ede30d93b6a5ff00cc6be43b187624bfa131c58704c512ce1f884b288df14ec2374a818a762a02400c245100150ce24d94328ee305cc3b8543f8eaa1512a1ad25907f138c67188400a82340749ea9118a7c710049bcc51910f321e441845b7807a00fc7b940f181e204aa140c5b705012e363ac93790ca119363ac864d0a8d0b962db82e4917b4e9c45e8b8ca707028ca67537d8b1a41d2957c5890b0641ca94cc5850b1616448e1528f8cd61a52925c7592a913c7602b80551e3948fe02b8055215d2e3e01e92e0964b162495c4a7d806654246dc4a51964a29f2523ca4714a129f6af98a7c948f0d4c52343d78eb60f5a5c6c75b0ca12e263ac937c932308cc3ae89909703111424040cd917a4e9a063c0c70199138e35184e2964b) (q (ReplayFast.packedGroup 6 0x25a4111819f12ea14ec0708bff1116147c4c28adf12f9251639e82e8928314ac0ccc90112e24e54966823729e2250446783b307ca1d2406b965703de066441e8985046259642a449418c9e505ca788d2f25ee1d244a2894f12a625244a0894d12a214ec3088adf0d9e0f0444388910d46251a900d2010e490ede11b83b725f94e564b89613125224fc97b80b7130a25a4b2b93952ca2144c4cd950f12f959460cf8535119e088ca7896510a8e5966445896512ea24640708bfeaca31d540425395833e0fa4b28839d1c3228ec9ca82430c31595e1fa848908b1595639583e4aa1f0fd41fb950eaca7186470c56519252145c4c2564d8a5626e2b23c7672bff1dfc03f49ad8d4626b2ae8c4a508b156ee8da93d520c156d61fa95a98a561162ac4c52b08c1559e11881212a2347fc44289f8aa0b0e7438146e587ea0fdc37254f18c5e53c24d1c9a30d9e4f144d754f187e60fd407e8486a9d3035c2305417835e505a24ec49d08fd195639286550c191c7607e871ca3cb479499054afaab24a4c0a88608901308b43ff8809271552b61cf8a9ca943528454e536da6da12ea0efc019002e077c0dd4543873a150aa26d5bb092d500ea6c8460a65b0eb499653698a2e089c9b445f58162113a1c3c5f5070e0af2567cacf15b12be657c8b06959f2b8c1798ac693ef27dc17a8acea7f705cc1a89440814b0294ada53d795b227bc1788ac6a7530c2c1b04a5594aa0bd44e94dfb9bf60f929bed16727aa40da99ecae315b20bdc4f7533ba95a27da97dc56529e12bf657e848d16012c8636f8b20a577081c397921aa55f14943045299967a29dc1a68b54a51b4a64957904f0afe413293bc3b325dd4846a839299272e483e907864b2acd483e8db864923852b4e8f195fe93f72b4c17a89faa3bf160c2d194fa9e030b4c2f18d0300160ab2737cc9721a939862f192ba9cbf0a54a3c4e4d83c256e271fd0a72386338486b4b7b87fa00e45bd4419883215ac2274e2ba86a181270ac115039203025bbc03908022ddc01c811529c51fce2b987f29bf7081c1764df38b064fea6f3c5830b464a2a6f0c2cf01520b226ecd4030b9533061b48cc1055d374e01c8097017e1e2c3c99229106e0ab42a684009b8b00f499e4db182ea49dca324da3844e144c2a34d8d846256a2183c66d060d057e99d815e91c7238c6dc4bd597aa52623f9c2b5247112c602b83f110721d9c25894928fbb1f743f982fc84d7190c2d1857f198a0b4c3ee920d0eda1fcc13585c9069e545223ac02d25f511060708225077e14ec1eb9541104e574441288b7104e21443cc82f70eb608bc946861101c215fc23a811f0bc202e43039211088135fe0b99505271535d61cc93a89a8f181c90792d283af067c1ce81d69a43275c0468a5695f327f417b8af899c3162c16986492b1133161698d8298cf0c7c6334ca185821f42133c135048219b409e85610ece099c4464c8d876a0f9262cc82710a2123c30880e127ae038424788270f32047c05b845e8c9f08dc32744bf836612fc2834c45a16e439c1b490f4982f164492d4bff878605cc3dc46ff8d1a17f437f4bc58d620d941a34ba98ec60f825d1c3b52c412c7602a95d295970bd4309878d8eb227e42488ba28cef051433b45a78b0a094a1dec5910b0a459a177c5890b0616348ef42ab8b064df2134c56b0aca1762131c24b05dd098613f83c907960f346a382611a422ea41318c4503ce35d460b8269058a36c41b48b1d15960c7c14b8d8c84d3351c13f8c170f1a2ffc02a826303ce35d46228dfb04c234842f18ba9178a0f241de83cd078e33143e882c90b1633e401881e118b20954a9683bb013e026c3e185ab0b4e1bac91492070c020aac134864706ea0cac4508a97161a08943dc4c179a8e09845d48dfb0e861ccc1e68df30cba190c58b478d982e0a6c3c64c1784c2098c0f38d751a8e2ea413f83cb079a3634577c31f16111e361308d4717520f34563426384c234846fd8d471752360c3ee920d04fe09946e982611a4237ec6a38ba91b0648a445185e3294e37cc21282611a4237ec6a38ba91b061f8c3c89511016e2ffca74925684c337ec6a383c9079a53646ec83ef0bc2371462282610f1a043c5ff8c17198a0afc6d88de71aea098c5774c179a8e3714622878d021e2ffc13083cd079253646ec8dfb0bc209fc94a8df10f86190c9038df304ca32823c6cdc5188a0f341e494d91bb237ec3c68db1057e37823c6c2611b8a31146fd827f07960f346f38d750f1a2b24a638ce08f1b37141308397059e37ec6228de71aea2bbc1e683c929b23764a8885e107de1e3405f826329d11e366e28397059e09846a3878b0f1a481c3f98d7f182e0be2577c397188a082410883cd1b4509861e683c929b237646fd8dc5188a54442f083ef1a8e098417a82f1021e2ffc6f88cc5057e36c46f38d7515de22ac3c88e0104c63232700c0350392030a577cdfb1b8a31141e683c929b237642f08df1198a0afc6d88d47041208441e39223294e18147008df30dd6385414c81e915dd37c62c58c19252909866e28c45079a0f24a6c8dd91bf609846f0ccc5252a00dca2687ca84c30f341e494d91bb237ec6e28c450bc20afc6d88de71aea0984a748de129c238043c988ad2445379e1e483cb295e547ca8b8de71c0239bc64642619be20afc6d883cd0792) (ReplayFast.packedGroup 6 0x161493443d7845e0f5a439c28b10e5314628f937a97432e8464c4c0f9742378a598cba1181d2c665d08e4095eb2e8471e4acd97423672523cba119a928ae5d08c5094032e8472249c99742388a4e3cba11c7127165d08e48937f2e8470549bd803a0b44062931a93770f0caad49b9844e4c421c0c231070126d63a78b188ee309143b849a7879e291a4d1c6b124e91abe29c86ae933f0d4c9e8499d8b1633e23f2c2430fc925e61e192aa92af1d54a2247ff84421ffa401c34d100524d62318527089d18563ac861492674e8c95482e09243144c46a43799242145c1bc49219266144449a43798a2a2722197c32f04010aa61bc82a906f5246e5d08dbc922b50bc2a3490f86860d04396820507c50ec611b934a85530aa492043758e5e50621b9c2e7065b1cbc10383e6818b031449d40fd81ae57a206cc87907f103160628247049210a421382a0818b255c4c080c50d8e25e41d8848d1346243a062c957018a1b1c47e40c59276255ca39873d285625844ab898101b251cc39e942b018a0d7c1248247053a01d448d943d13690316a39824b04920b9c103872f254a091c1f3834b131224540428759287a54cc03a88830542233406240d9930208c4080853512ae03f4124824b06ea0dcc17b892112fa4e8c4dc947305ce1cf430580d928560cb44ce492192ae26041ba837305ee093412590ed06d242fa1b9c2470496268c1b994730e7a50ac4cf93e5069a24821bac95713020dd41268249049651cc95282e70e6e57544d343b181fa092412592a513810dd611880fd049a0bdc1ba898f274626e44d286e9137a144c28889310762270a4dcc50f05ee31621bac24704960dce1cb82c8865b0f0c126824904960bdc3ad822f21da42fc843837306570dd4195832d2601268e124824b2549266e0708af492f3255c07e899b121b25e4486499b92ae03f44c2c491091e26fa4bed1e1131e25e6245890884c7145c4c740fd81fa18bc1314975849a092c1d78e8a92d302dcaf4495f877225024adc3b51283091c12582c892530d0c1a0872d2c850e3e1c682032caa0e3a374c1b90dd12476443849c923316cc14993028bff2cc42ff9464921716442c190229203178ca8546638cc64c5a479c39d16b123b61138225044628aa374c24d04961ba41ca46e58eb64e1a346c22b159a33ca30ac23109224baa2bbc2f51d690ede3ae83b68aeb119c82e456f81c212349b195c28ad348b49c1452f877e068467645218ef21ebc0e8449d8e9e1512202c74f01be573a1fbc03318c10fd61a9822b07ad007600e808487e71014257932e876f23b459540eb845a534a00ec3b7003a03ac2bb85690aea15bc48e83f32b6a271c11684892a6622148ff848907ea14ac253849b121626ec4af80e127e6047a1f9c94101d50fa62c192670b424d6a1dbc9c5003b007448c41998eaa247a013d343287d00760ba83b701d61b944dc8929003a25f448089850eaa268cae7401d876e0074013816b12521a8c0ba8221093a2614431875511e626e407586eb07d20fcc4ba852f03320fdc516809d02b60564290866b0b0225f434a94eb2b9d14be1a595bd0ec2522224ec52f01d50ede0758919076e1274297c4892b691276075852f130a0fde0ba83f70eaa08b4516959f29a50ede1a583b72b7903c611a80cf01e106661fb8755045a56ac0c886890f56136c441850f287d03ae4cd80850e9626e448c868d033212744ad89850c2a0d2c4bc817501d625a44be95cf24ee24a230ac919259a02143a588f313722614116897902ea03ac4b4897d0a22573c2a28883110e1eac43388cd0c2925a64dc83f507ee4f1490089691252067c50052cd87ea0fdc36886cf12d24f144be468d810a23cc4dc8353130a568496689291106221c90087ab10ce23344be86cf0a2225e430ac5350e960fa43518175151e55d4a258b3111225104346868b0c294b3698c85112b4225f49008928a4b3147c26d52018a46505a8f2c25f26e140561ce93148c2b00bc2ce813f249e1e7441c88590ac212e430a948b28c932363b08c8c9a6f4f5480a4c19a02a4f5487b4adf859e0b2c1d382bc940f1d6c17986528c9b122c308864c92bf0bdc17a819912bd253e4a7882c93730efc1e2819912b5018601f859100c126de3e68ce880c334dc03049b3a40e24ba420c46724b6210498f49b18ee60fe24d7c1ad071926b690089f8935708fc01b809927f9268e07080eb12ea53c44ad4971a95a52824b2d2510a0903ae06f80eb12020fcc4ba40098b12178430188a3115648b441a80090801257601889538b16306412a4951851a0a124a7d22925a525362c488da929349c420049478b12180c92c88da927f13aca5b492f8b5a281a482c7350e291276482849d13720fd425395a887e70fcc1fa893e920b26c424e89b9129a543c4d78949016e06644a389b312ba24145e3851301ae24ba4a6c949016e251c4d98905033225742878bc713612526b09849d2c99251e24e89b912830fd429595d0893b1274497852d093a24bc06b9612893b26c424e89b70e9626b40cc895d078a0fd41fb8535044e145c2a2887f110e2244a3b89a2893b06644ae83f307ea182c309861b136612744d5493f893e576a0ccc19912e2034c9af4199833224fc296892887530ea48f2493f92e206644a0894712ca233c49f494792324bdc48094f11336)))) (q (q (ReplayFast.packedGroup 6 0x143c39c82170e621cfc40188210b2e097400c835d0692029ca2a955890431cfc10b88211722214c1a4880306b9214e287955290872fc46dc8d769007200c410c5950a1e097402487509007143c39c82170e7e14f45c88361069254d43cb80a709b51e6e2e8857a8eaf004c050950d1b711d4621384628dd333442758cda8da701540c2406180c238da354c17501d5195602a8057030916a607e8b788adf16042c28cf089f719ac3368deb150a35da115c22b10061d5c0b9825f0b8256944cf44f38ebe1982278ce49003912c60208b4888bf19b42c386f90bc61a5445f9229026a33021eac14b1c990cbe09f84b88657163437b8773258505b62c9955081fb2a9c28a8b6c818b23f4062899701fa26244a083b512da0f54248898081fb48f407e40c5927605b406288fd05e20bd44c484b112d905b647e893b0d5a0cac27880fd018a037c2328941072e26244b686130e9a08bc9d38827103e20a440e92a725a223a427983ad01ae259c368816d12f6149c222845e82db03141e2824d049214dc0d387c104020cbc34e816d06922582279c6eb12820eec49283670dd223ac9da897a865724ec07e8247096226244c08491065513c624d80fc896303f43b1862309424dba197c32f114110d63c5949a88674f548914379816e49aa195c49b282108f6118811e81fb0cac11e80fd06f2270424689ce86f30cac07e8379091a1ab44a143798d5a252a195c5a9047b243407ec941072e03141e280fd0c26260429a875906f21aa417a80df04620aa411e961527964e8c4998827103e20943cc92a7116e21f49688a07005a01542f1857f0b46181c45188ab114a48a490387870f221db4a4c8ded00fe526c2e6819f065635fa154c23101be0bd43ac85350c26214c42687ef0f3622cc96882e10242047c97a865300aa00b42f1857f0c0e228c4559229240e1e1c3c894991bda01fca4d819f17fd08f607e83790d521d444c08231018a0bd4309938908ee20845c480c50caa10cc21a83ef01be0bd411e82a9258e4b9c5e38ba710fe00b402b857f0b4221b4303926d11461b4cb1184b109f50aa6062865504620bd428984f109e60aa439291ff110a566a154c3ef0462031406f82f50eb214d43098941072e0f14565959b0ade15fc43f802d00ae4a9c40787c117aa0aa41704655886a08c406f82f50eb2184c96886550fda4a9c44387991166368c09092f50ca600b42bf8d9290431aa407e83790ea24e244c080c505ea1d64309861b0fda22ec96892f50ebb194c2bf85b88ea325044e183b513511aa61bc894112221aa41da89028d530de448889091302031407e861312820e5c179897d274608cc45e8827103e209442892a7116e51a43068a070afe257c47b85130b7352dc916921886f323f44c080fd06f208c406285b905ea19a63098b888b7316e4062851712d22f1a2dcc0c505ea184c06f87590cd21d449d680c505ea037c30982310ea21fb417092d10bf617f43ac8535048e09242e085b910a61e6c090811f00ea01543ae82a111e116e606282f501be184c3a887ed05c24b442fd85fd0eb214d41e2823d271211dc1f780a300be20843ae8725178e1e5428886f10f82212435486a70b71208606287ed25a24e2405183ef05ea037c30982e10b4617ec2fe87590a6a0f1411e92e70a221bc4a5b88491122210c34f88968ebb20544a08397018a0f1411e802d17aa526c368878b1122588c15447518bf608c4443879910a25144090811f005a4e2404c92428cd3250449883b31351186e44389f886f303141bc80fc87ab03141bcc0df12820e5c4b493ca81fb03f430d85a9130225041bc866907aa0e9c4b343d5935226844ba83d48cd325041cb80c505e21d744c793a324d6143c28b8513104e02dc4288669134a4e64a3446698dd225d44e5437992820e5c062892b1b3a1ba41d38937125a0de4178898e8c3723f407e89810cd2256c30d89248cd326044b680c512820e5c3ae896924d5186e11e899711ea4fe22d4c9890d5a23e21eac0c50c3614ec4928223132e25041cb83c5077625b41b386e905e21d441ea897b104e207c41086cf0a2a4f7c40e8851254e1f0445887010b0e4ed49db860d0b5219a43f2490d930a243297ec0fb00514b9e248823126c94b4e247957ca59b2504aa88e3d0ebe1c62955c001001a05823eec7dd1b054aa609f84baa54305cc075449d8d9e14443e0887f09392196144934f04b9094611f8250907f0ee40f845b9907e24ba2dac67f0b2e556418a801904e2097227cc5b50b71138e271886509f14a16260867f02a9007600e941c8fe700743f946e1803a1b8293dc01d2c6d49d600e9616835700740d54089803a0222920c01d2a91031e00e80c686ef00741bb5239803a57b2313c01d0c4d487e00e9284a4030074aeb4d0d803a34328fec01d28dd47c600e932681df00740774e7f803a4c3a724c01d25cd391600e8e7e9c83007491c4e3d803a4a8271cc01d23f9388e00e91f080530074014457b803a15ea705c52d25e1378e324952a9b7b1bdc3024d9d928225d41dc892a99f318241dd4cf38b12487a400c13d0cda200249ac93508b926d611389b48f5b0d443d64a078c26281a420c589108125c61e7897099db08ccb224cd5815257ea4d1c57913452cae3ae8b2a95271b745494c998b1a496a155c591055531863b1927a98b3) (ReplayFast.packedGroup 6 0xae41dd406180c207ac12f80a10522164c11fd313084e1d04398866080c3018428784db08d214fc0f5931d047e10bc24987450b4a143c398820b06ca0f9416284608b4b004c2b78b8b0dd216923a2c061047e2e2c0f5846900260a242d2856f0dd300bc4788cf1198e22941958cea8927004c54287450e82086c10b873f2abe114c90d84930dd24a042b788bd1cee23c2374c53d0a7e15ac2b68871089d124e29e853f003e0084ab2844e847f143c0f58291084e118c287823f08b10bae02b8119242d08fe3a087310a7a14fc055844f0cc209a2030c1eb0a1e1d04398853d0a7e018414884270cc211642318269173101860f5846909ae132c29f931d0e6210bc5c8928d0dd2011c229806119b60bac24940618a7e07ac98e8469085e135c5c884cb251a1ba4229804700261cc4175889700c208fc2d2406180c2381211fc73103d6135c5c884cb251a1ba4023801305d6097c0c283ed0b32092411f87be85d70cdca1191eb23ea329a11fc03103d6097c009818500ae135c2658b91251a1ba411f80470e62082c429827906be225c1f2866b03c205ac09b93d504aa0bac3e148538026551457193d512491efe11f80e50e721cfc34388970af619ac2ed87bf0f9a535a374c853117901860308d868927331c3748cbb09260fe244bc56f19b64e5c6f5446983d610a4033828f086e0104069808e886f143c23142eb87da039429e853f10721d9c2b088c90122176c21b844f1bb907ae44b846903d60d2c488892d18f2004c2c280e50d12143c105821302ae00ec0f693d51b6a352c0e680850d562a9c55182eb027e255a496c01301ca331c65b858307f220bc3b685cb0c8633aa495c03d02bd244644b81eb12224a340098d11094a039421482a106c22b8c18e892508360fe44169207285a24bc60449259bfe190c6a549119222225c0f580131bca160c9cb8cd69223143c2448459091211a444b801303d6557c63c815712561324488858501ca2494933882f0eda172c5e686411acd24ae287892b0156118a495c89703d611a4211853d0a7e113c20c857325f6008415082170e7e0d941b094cb0691225e0f58427125a24ac44b492d884e143c22c492baabe11a40f584d709921084213891127aa24966808d251bfe33846a549118a7a14fc6578c6f198e336c6668cd7048200f41f5813f00be0fec416883110721d9c4538c5f01223344227955f19d64bec65985890dd63212484c8072a0523f609f88f7807a555c0b148f5863a24ba45fd46117dd1c4e088964e8b4b2f7c9ea8c0288d31c4c23485a5084238822d2c4690e2616942108dd68b4b11a438985a50dee108470e45a5917e163c6448833115e11a447a87130a1e240c2d2891109b516962878a851af2320420e88f70b4a23f423149038b1e5272234c8bf11ea1c4c28784691206163c4888c9109b6322454289090cda3202488c4cb085a4f546f58c03121b00c473649098b1e1dca481c8bf27aa3812234c713117e23e42c884691a2a017c21684271852392ca778d6c88d322fc38988f511f2164401f8401105a0fb411f850f0dee344c65585ad09963954213866b08c611a422c48f99c0a1bdc6ff48bf91ea1c4c0f58caf117e31ba47bc50f11f122fe6788ceb0dee22fc2c388f70842333247ec573175923de47b824107da16b493648f58e2607ac47a8cf1195e33ac2c3824111ee22942108ccd07da16b43de883524a6331a452c66b0cda229466d48f9883a116247bc5e10bc63344aaf8cb291eb23d42c5858f1ce523d601d815711e3143c26d8a85272e09547028dff1aee1f2437b949e91d71a542ad9222917f199c33585a519b522f62878cf1198e30cc2f38157111e136c452ca851975214e9cb885318911c4e0f580130ade55143898cb7272e352a410c9b7106d1c4e688801303d6208428787390e62229438988bd19d6190c37b8b0708520a8245ec013104215bc07293d51bfe190c66c8dbc914b15bc072850f08b2557c44b864b0b96227441a83f9198e37fc6708d24912f37949ea8cd690a7004c2f38037039631cc3e582eb0f224eca410c0130ade0d7667893971c0907ae10d820b06ba0a5c14a80131a2220844298055112e04ac0f58e051ada31ac2c194b883d7004c5968b910a1e136c5428213041607ac4528dff18ca223c6c248a581ca143c39c87310e262294933882f0eda49746b68d3d111e30f244bc35d052e20845c8850f0e7e085c26d8a8506920b14398820b150521c601284c490a72e4428784db150a2cb46148c0317e200f4336832b184520861ae8297165a2e446888013052a208444b820b04360b140958597048203941a5885318062f4c2c19267105a20d491688590992300c1f58c15027e21c434d8c0d0cce557c3de8be90bc6308a429c50f0426082c0f58689048203942998055005e22942c1926711c651846cd882d105e214c0c48183240e1db41e186a5292a172c26482f501be1d4c6ad8c3d0d82050cab548a58a7a352c62481cb021e27ac4f3851113d1225e1058c8d06ba0a5c3a088210d2e1bac14a82c50b2e2cb46888013048e143c39f846308360d7c2df831d0af6176c4298c0318ea308a429c0e500aa00bca1687d70f0e20d403e92671a96043c62448218e62082c1f2882106bd200e28787390e62200a410c50f0e72085c398873f0692200e38c80a686bb)) (q (ReplayFast.packedGroup 6 0x1ec0078b91002615bc44e889b106a22bc1fc92bf1c09003e007815f00f602841ae95c9150a2e2c109818d0026160c933803d086e1e7c2118468801f057c03d80a12b920d745428b8b042606340098e05180635dc2c086bd060e003a1aec0a100f6084c009856f010a1af41ae40a182be084c05083510109028603d82130026057c5c5818d07c602849338672814301ec050882d240e24bc214841b18110f8e109807b002602840af8b8b031a0f8c27a8cc71806161493484230f8626cc6eb44f587c6084c03d80130142057c5c5818d0b06499c9cb882d17be481c211892f19990f8e398820b00c221c41f1873f042e01ec050825f068e4b6c109c21300f62e2c0308d910f0201842648da1027e01ec0098d9124ce20dc3d3803d09ea0b1437a8c4289eb018403d80131b22499c41b87a7007a540c6c5421380f62e2c00980611b22499c41988af106e1e9c2c1853d2b9236b45428d71117219b40de80fd0d29057e03d821318f2018439f821700f6084c050825f068e004c0af858524d251fc3e581370f4a157c403867f1211084e03d801302be084c2c293970f09084e03d801302be16140308d911b5a00fc64488370f9a230a0afc64502be300c10980b70a1e13d2109c06100f61d5c5968b9102be143c398820b0426364462482c507c607b46da8d4b039a0f445244785a9ee38123abccc702bf057c01e807b165a004c2c1875707f1057e03d80130b061e14596815f00f62cb432281cb039a1e8c5e982c517f91e8e214885288d320bc3b6882d240e03942e686bd1b0e11a4710479f80f6004c0308bf518522fc435e8306886f01ec5968b9100c2143c05084db001e1e7c5fa400f80f6004c00793070852034c21b478580f6004c2c184010eae055c0308cbf00f6004c2c18401105e1db441b87a701ca173435e8cf1099222f23abc061197e20bc3b6807b0026160c0728b8b0b9a1af426b8cf08c8b01ec3c28b2d0eae331c01986448eaf01ec3c28b8b006219143ab805528c6135c70247578cde028402b94631c09191603d80130f4603943ab8db911c6518441b86bd0c891e8e03d801300c236446dc803328c220dca948cfa8c8b54a4322478582ae200c44b8a8500f6004c03087851b2235c42c193228f0b055c4018897150a00bc03a807b00261b4c3c287890f4620dc421813d02c11b4e017807f03861b4a44bc06100f657246d087571bd5200e03d815700c212acae480a1100651846c8480380f6004c0ab8075095657240508055005e01fc3bf9207292a200c27588972abe1d5c69282d31a95225e03d80611b321d5c6ee480380c201ec050825f0a7a0a8c52e47459b5a2314656407b885a1d14601807b09ae38142658deb00c2364410b873104161cfc401890d198e23c41a383e725b5200e3a2807b09ae23e207ec0fd0a2e14445524745885a4f54401807b09ae1d14030850f042e082c39f889719e230a44788033068e34541fd882d240e24bc18f8d872a6e4bc4a114897a7aa200c03d84cb0e8a163444b88f119b622945ef80570066236c6cd92e1105a20dc41981350f1222bc488928f0cee1bec65d8cc3084e335c1ea81111865225e03d84cb00c2085c39f8347112e2f8c68580330cd60cac68948978b1a4f544018745112e22945ef803311b65184970882d06a226ca44bc80300f6135c030850f0e721cc41058897072e1bec1f1871716b22d041e8834d117d225e3a2805f0b1a225c5fe8d4529de109c6df48f18b2a0a3495e480380f6135c0308dad09963684335842d17ea00cc4014781a7aa32fa03dc42d0f02085c030873f0a1e01ec26d8a85068a086c398820b0dd223c46438bd9084e326c1f3813318fe04644ec491186a253e2478ca8500c21e7c6d68d710cda200e1958da88f3f2a1429e879f026e04f42628bf11b0e199c0c6858d24a6057c41981bd115e55e4526479f90061e7c3ce882d02c2494c462c18d1851200e5f88d870ff70634aa5479f826a1fec336879f27251fee614818d2ad11e7e2c692532a9620cc1a8947a8f03085c030873f0a1e01ec26d8a85068a36446488e051aee04f433687810f3e300c0c681610f4a23148fb8dfe8f3f04f40308d910e8a246468085ad00be0c7c44687fb241a09ba3c0cc910dd200ec67e8cc680f701ec21686e98dd200f40198bd88dd332440178c0280f713243a280610a1e082c109853f100636446488deb027e1ba4663889703da36d40e681630f3e1e04213842d1bca300c02b818d00f6293c2468a4a8dd3200c64884c91bd604fc0308d910e8a10b4601818d0dd1200e40193d511e124267238137062e201a478c4c919b631bc09f8061197e10b41fd8bdf106e06346e048bd99b6334c6374803912e200c1fd4897884e21c2401c8370f4e1cc4105806107c6132444b92db1006321c4848d8a912f164c030850f042e1cfc1a283470b660a34966931290e3143c3df48538a1e1ce4398853d037a293438c87bf858a118a3a2c42100c2365c6eb87bf09ae132464a8e11007a04fc3a29555084220ac64a4745884206343a247bf8842375c0308d970a1e38842c687bf09b6325454292531af220b4419813d0cda04d4457954b27260d4434947bf8842132c708866b0f7e0cac70e47bf884200cc3a2c42d18111ba67238e59038516962d98950892726cc4164469863e24ba0f5c2cf0596) (q (ReplayFast.packedGroup 6 0x49cc6f24185980604e45e98821182d04e60c28133027111a6007846b198e160c99c8cdb099a2a14678853d197504e6007846b0272115c66b4139801e11ac9ea813887ff003c23593391c7613345428e4b0a7a35ea0c2c185047e04cc668823f27aa377211fc00f08aa11aa0c2c489026608fc009842f08060614946846927aa0ffa234c0e502662f7c663938d196d0ffe0728c0329ae1f143b68a231bfd08fe0998421047e300c6638dd700ae352c08c927e847f04cc11f813307fe11a408c93d5196d11a621085c1001e14fc9ea8ccd00ae119c5178a3114661a8c3aa86c519d623446798887045a15121ffc489172d0f8e6018133047f4f545ef42178ace1762109c00f08d6336c2678c6e8273115c6f241338266003c263846a826704e40998da100c204e40998dad0cd62fd4007846b0a6613546c88c870dd216349708d7d027e20b441b883307fe481c42c87a7115e0624954832f02c61a540d0874b0426100c67d85ff28ca0154a4a8ded10d6366c06f8bfe8427003c2358061027204cc6d6866b1b2216345fa84d50dd235f441988af0d2a321c09f88370f4e058c416885925521b3c970874b03420cbc35183ff03060624417885510722f046cb8213002610bca45845108de3662109cbc1001e14cc2e084270d8a367c468888704021514084846d092904ce1098133047e018410b8013165a1b4c53087890d7a20dc6dc8e04842f08fc09c8741042e1cc4105873f0b2a109c1f3866111ca4c4c1a34213801e11ac26a813300c204e40c68745165a3244210858d192a015c6cd84270426326a099c061185204cc0098b910d7a0184614800f08d6131c3748c150cd613d2099c061185208fc09c800f08d6086c398820b0a7e131c26a86e9180630545ec858d027e19ac1f3842707fe13d40998c1106a627cc579848d15e108fe09c873104160f9c007846b098e018409c82170e7e021496d8347051a004c59686bd1852381472b813f266504e6007846b09a608fc14b8b2d0512344423481390026160c01e80e526fe30a4234823f052e004c2c182891a222cb409c803d01ca4dfc1a5800f08d6131c60a866b027e160c01e80e526fe10041f183ff171e20b441b88590f4e0cbc92782211b6104e60098583007a0fac12080e50696003c235853317de2efc32a80611ada35f46cd882d106e20cc417920710b21e9c3c488af0eda340c6f6807f0b9a172c30980df0d4a06240c186bb02721d9c0b184c7033a356c980928f0d9e5922234c23f1a96086c3a0828905da0a5c68880130e6211a432e8925162e0b4c1608d2488d308fc14b855e847f08fc25984690abf300c62480130e82086c398820b0256352c32e89250a83043c50b44b388d208fc009800f08d61d0439c873100920b14a148dff1b6a1c5470286f908ae196c6f28641160d11a611f8013165a12cc0249429001e11ac263855f0b0600f40728401105e1db4234813f0a823952234c0130b062cb401e8731009250a41628401106622bc41b87a7016e0fac072800f08d61d040b1845708aa196c2348dcd1c6a39543358d1f0fca0b0469a44699062229c2348e271b8638ec2f086f9175d11a641b87a702c620cc457882d10b2039433592552c9211a46dd8dbf038e178432089cd0ac1157e007846b185239cc6dc8831114e115c22a8e4b248e38da259c23f0026160c596803d07d60394007846b09a6131c2598bd32a7231ac6328c551b720ffc335882d106e062459988590f4e30e4b2481632abe06842f244b3801e11ac26384d3047e2cb401e83eb002615bc41688370f4e12ccaaf86730caa157c69a8e55027e28da2afc23f00260fac007846b09a6131c2b7882d0ce61954417876d165a00f4072925d0abe04fc51b8d188ce703946148c1518462fa4322c66b166515be6dc83fd184512ce11f8b2d0026003c23584d3098e12cc2af813f0b0600f41f580e50a7e058c0b08221037e19146148bb91846303433583fd0bc2592c41685610de61bb412089770ade25ca322c03d027e0fac32a8db9105a28dc32282bf1a6919166dc882f0eda00f409f816102c606fc110800f08d6134c072925d1ada17966dc882f0eda039492e8833115e20b442c88390b0619ac9478b8f065e1d2c376845d083635346a88bbf08de522a2afc00f08d6131c11f801301ca305472a8db9105e1db42a0d25d1ab512ce01e85410caa36e441688370f4e1e4c2af8859245a160c01e80e5178637346dd8dd11b864c7c04c85e10cd604fcb25924f2c920cbc2598b8f02c21d2c3768221037e09042b7c46f0309157e0e48163002238022a0cbfd182a497c3f392668a7b163499144699b6a4b846e8423f8b2a097400c823f08d21d0439884270a7a19842b685d88a7b082c10b87310e7e0d941d383190692571a27acc0325c230a2234c7310416179211fc595047d10e61f583ed1bad10de18e836087c7017c120813f01ca0fb429e853f24ce0fa44168cb10bb621643b392a9012210e42278c0c86bb06944bc4307aa4a24ba109c11918fd05e6148817882bf0054a0340a18dd6558a03dc00f09aa11aa030c00f09a611aa007c00f09ae003c03d8b91002615bc26580610142331c66d8cf10cd61502050c061001e132c03d8b91002615bc07293971c0a37ac35e866b01421732030c00f00f62e44009856f00c232fc9cb8d908143) (ReplayFast.packedGroup 6 0x210487d49ab885a197a4d4c2c308b911ae2b9846a934b1174227851f08c526865bc8b53073e2a9a4cfc3452b6e38e2496c92d04920d02273c2cb133e0af202ec4e700b9267e165837f059d265e81a93d522c50226adb8088931f2d34a348b0c92430afcaec44a9875e0af2251c15100c10ffe06984a91242109425183ff2c0e33f43c0c781059526265a98c351689261634c8e4491e723cc5a14981a97a0a82057c0af057912a625495e4924312a432f48ef91de24824bec39d136925ee2e9857a89f313e42bd43838706084a4bbc6dd00f525d639b871892e705d45ab496d97b6498a4b4c589286a180a096c27f0259259e76b9155031a3f02283d27b0a0d02d610680b51c7125863a7936a92bf160c60e83f892b700f477e42ab855626c24abca9515160d3c5464951ac32496a4a5c03f1bcd02c6058927b089d250ea2692c29277015c02a9098926f021456c8ae129ce295a3e7c7cf125d24ce2c1857f224124c601e8f66925b20841a2492582e652d4a234919823251b2488c821069124360ed929c8d8b1d4c36249098eaa1d2c5d949078b1a1644592907691f3164c105869a82cb06340b248619586145c2888aba8a032184a4643958dc60e521c4c73511f1077e1c4850103bd23e62fc882091c71d7c32e421988921f62095c209043204aa464c52b08c52316094812500c1230e410807a80d701ac14248bf85c60d2245ecf1527aa3d1a45cc33d00f5229653a889d86a22cea44bcb4106a229ea438c9d7069a2822435c08514f6511c5a04857a3ba1af48ec485389fe5572421d55d0a4a118a415d30908b1208635986b10af5201e26a84628be717cc03d48038852116235ac6990af5065603d8395032a1ad23f3d0ab2b39119e233915c8fcb568c79e47a987be0f841038e828f47015408c95de8f3f5034a04478588c61e0628f955c8e8f1d1c7a047578b461d023a3c115021e3b6a233c46723411d1624195768e8300f4353473f8b4208e239cc05529dd1cc62d190988e271d846fd46f582a6136a374c5a10d4d1b861698055006601f43bf8789240e20dc136854b11b51b4e1698df28d4f160c94546818b0653ea11cc58327dd04c611c81308a1b01542d1850c8ce7052c014466f8dee1bf48894665810a5734531465b869e021232ac44f0bcf49ec28445058dc214122f2c72d0e7a19822ddc1cd0dfa2ab22b7c1bb00c1157e37e86fb23b90e161658385059d14fe16981cd153112663248115252a215c24c44bb8ab6176c25d84e9089d14ce324933489f719246de44f9a46e113a27ad4e3146e1e2a267c195062d12ce37e86048963178c6a34495a2de455c37e9172889b113428341b5836a11c60d8802888df00b492b446d95ce1ab45be4083aa664a44041446ba612117215dc2bb036a4fc2037c06f00d60182234c0330e25119e7e58ee3231e070c3c48837231236e4771443f91721f9c6be43ab8dbe0eac38b44398da20e749b343ff89524e121f1c58b04a5003e00784b0847f003c27c421d801e5872052c00f0149086e00796408427003c67a420b801e4e920edc00f1a8106560078680825b003c2dd40e5801e199205fc00f245501ee007874680c3003c10e405b801e076c33240138022001405f400f81ca003c09685e6801f0f8c10580e500c2003c2c185890b1a004c655807b19d60a649a48e72801f0394007846b00b613545c5405b80f6109411f804101ca016c0308741032a246409d831d043633346688c6f04260fe4233882d026a48b433b9383197632cc0a580a924e9086e03d813b0e82086c160921a832b01ec212843907fe06546664439832a32ba1ffc23f032a016c0308cd107f249c462f43e381ca01ec617820b186633f45c840e581ca20ac03040e5825a20bc3b68061002603942c185cb00b6004c320864b1acd065667e807a80b7018403d842d0026160c21184291c1a2f2403a800f08d614cc26a8c9b007a0ffc26984c70802392c71d882d106e20cc335813f107221643d388af097259240b192bf251e137c0d08221032a1ea44368779276a016c23888c884174f540304185895a1a9c272413b80ce0a4c9dd4139873e04ea099c49115f5018603d842d00f6004c099806108523792030c0611c0a1604072807b0846375c21c84fb08ce3774aaf8d251bfe190459996388267004c0308e0500f601d4007853f16be2d6c04286bd14de08b40ba93db287d04b6216807b87c6018403d812d001e11ac9ea84d5192238140c6812d27aa163ca318c8b00ae19ba096c133001e11ac09684d518dd04b60998bdf00f6003c235818d00c233c42638cc72a9a336a03dc133030a331c099818517be04e4619843f00261084666805700f631bc1f5802d1776003c235821b041614fc26984c719e2336c2c688a51afa04fc99c8b8f105a20dc4198a37031221643d388af19660cbc25d924f251e557c21381a10d9e1d2c6688cd7025a02642378111120e1d9a21fc07b18de0fac0168bbb001e11ac32a858308d2062426984c7080233c466d882d106e20cc452813f245a21643d388af171e0cbc25d869502c628dc35d81a10d9e32ccaaf8cd101321d9c2ae8241087e11bc5294185a7aa061403d8c90830b061409c8c491bfe4a543e587910f4a162c018800f08d6131c6f583f1027e11b46ee89ab29c201dc0b0446d801e11acaaf84511a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1172076c4132c5901a62fa910080cf1b743cb400f885a003a032c6411f4d018e39e8388801f03b4069800e8083021456a835114ad003e007836101da010403a808f00ce018c0918a2f00ca01a424d811b0f521eb208dc2c305ce1eb2034c06501da01040478123001e0d84517806300ce01a403a89fb07c21ea439784850f59019621480ed0082003c1b08123145e023c031806700d202dc03a806507be0f843d4821f0e5e121455295812afe199406f811b23fe22144fc8ae080cb03b41b082c500ca5604abf8ae109225042091c123085226ac99e412388522a64007836101da0104047806721ee019487a91010b06420c03490f921fa035c0af8f9b267e20b44188839114e317c87d845521fe440c32084b280cb128c87b400f81da034c09180ed008226d4047806700ca2a2c0448429001d022604482138e5a0f82007c0ed024601040478a2f00c6019c00782c10715003e1a58123084628c40328a8b136a28bc03a82c9001e0f74530821325ee27d2109c3cb2ab2084caf88a29286e04cc9088a5c94c303b40208a6113e92a2e0918a2f01da0104047806700c627ee161838b85ce27d21a0c3192b0a084a032c36500c9048e07680d3079603b402080c5136a28c40478e3900ce27ec091834101121cb439e83e1074e084a091c42901da01040478a8b01ae28bc0af80b700ea2c145718ae113de2a247d09109039a048a057ca41176612345cf400f81da01040478a31136a0f2c00783e50e5a1cbca9d927507160c642b980ae951727ec0768041011e018c06289b51c7228c41e582c307b20ecc1d382c507b6003c0778a2f0852019c03182e700d22a2c03180692a761cf42428a8c95170c6467b856d0ae62e0431849fb81da0104047806700d203144da8e3914620c741b28a99178a0d04044910121ee420c87c83190e6a160c25189fb02be3e6c249933e93f703b4a1c82c11a6d128e1628d36829f053c25145f58c82440a297c459090a17d2032c0ed0082023c0338065136a0d1c29789fa950b29ec5228a3b14d51cfe1d981f08adf00e45e544f585962a2c1674131876a0b3a079c721252503b621480ec81df0f1c1ec83a70add03b60778a85026203b4967845d09ea03bc542813101da03cc580873e81df28bc22e8a85136a03bc67e8423157609a44d24785857e1ea2077c0ef084628bc39f939f15f615944da89a48e7f03bc3c28a2f0e7e2bc69078ae28e7f108c39f4abb888e50dc56f473fa7aa418c78a95070e7e414a27fc5db134903be542878508ba3cb488c803909fe040496780ef2c7e2d2485f913b0b1238c227accfd16b503be27f8a85026203b49678e0902021e1488c83eb1e5a00e422e8b5b048e01149cf842310e603bc2b29125210e04dc57e805f057e13d485f44ff8f0a4464796803909fe43f489d8589157610040229357106e20bc89c84230f9a1db4578912489ff26d43c291191e5a00e422e913b0b121004416883910b2108c8928abb273e4c1c72f8565210e44f42078465089e201c23184e909fe3e849249134950b2a64583804526ae2a14211878506ca45ac79e916322e255ec39f4b0795321e141b28996950b2a645424abb8f0a5042542c78506ca43f23c2c42d160e28bc3c28423157650dc567478595322a140808b2508461e12542cb2508462a142328a2f16ae2a6487b8f27220243e401c8583080220b441c840f21064c1c5c4ca9918312d6e16585f715bd25de3b0897696af108ca1b89ec96930e9ca6c45f38bde17ca596c3b307612c961b28b0795762c1c079c0f302612c1e5178b0593de2b8c2488ae096034e7c2b289a495ff0c3c1a44afd859a4b1415e872b27520e4257dd43713e92bce8dd93d520cd2bc6444901d273e165ca6f913c8903135c89e432d89020cb423f4abb945e2aea3bed5830efa283c2458a14846b08d49964aeb832608b4adf4abb95c22b6c2458ae2954b04cc87e4a9994ae2b6454ac35301092a36099941095170ac41dd49f595c627bc17a8ac6815b120423f9437040e085405647ad8f5a27d2542ca2f0265297e9ea901c949700fc54248c38796230a4fdc73d13f51eb609987ad14bd210615a8a4a88d715ac2b2846a8f0b440c79390f721fa44044208039258619044188943114e39842328785216d256e9ea803912b52a1601b803b1e0d2a0e54194d894bf2bac580943d14bd03be0778130950758ecaae485388ba214c2314a61946226d404792750e7a54ea10bc56d042d295625e850493f726d4518927513d927de15b8028841308240f447ad94aa27dc3d689f105ea2b224fac9fb160904ce4fa813315f9297657f8b07160256c452f413393ea4b4c0994a538c4e1212527d11921da44f421f8fa0949709f42bd4a3390420222518c019260928be25289aa944717844b449eb90b233724f3c7f9242a52da297d46701110896112852e887f00f421f42a989220aa200ed47300391fce2b287f280b300e402c49d98d8e39fa484c6c71c810176025805c889b1d4c48442bb844e4aca0dbc1b7089903d607a82ba87571d841d549cf891e4e22363c6c7018927360458087011a0314014412d84be04b2220c48f0881272e019964e8a5f14dc29749c38bc6251a4e0c3c31afd26de12196228dff1d4c37f4377849a0dda4dac01725c526ce07f80609363178c4b448419e4e43f487b90f92206) (ReplayFast.packedGroup 6 0x175c1b2864f097a129432f85d706ca1d8c91d94c10bca531c03d8ab908c611640558d069573129432f85d706c20d943b194c10bca531c03d80c50ba64804722830d0c662bea25ec0c5094a197c2e985d706ca1d8ca6085e5298e01ec72284bd24b12ade024825c8fff2ae42888ab685af274416b46198c321ffa655cea91d6e3af422f8eb298d7436404b8f4a9217242c80c8585223d31361389414899f31ac2674adb93de2b6c2468ae0835306a426d421b8d66086a524cc4d1491322e18f8b3498133024658851498ff042c96d8c18823b08a408e429f853e10ac14e4c6f8b064faa564ccab16a511c61c68dab08e10bc61788ac886fb067c1be4b7799160212555cad715ce0e6c56c473f861631fa02dc21100b51b8e06b873e872b1b8c1ca43838e560e0a07dc0fb155525de1e38976846b033c11a47f38d8e1fca562c08d1df119ce126867287e70fc41f942ab8d120aaa0cac3c90329127629b849c958316345bb405b8406016a1f4c3ed07d10e0e39b8382957b00cc35342198936105410c44c5898a2b0456285111579105620a8c6e99670f8495d83de98630f841ef872f28d52ec604b949b25be0ab2551c423196507be618829c835706ac0f745158efa265a0b3c16902ce00a2262c5150a2e144c5d841ed95462a9c4318a44835307b40d481af098932ce21082a499631994abf82f52b0132be01781c3256235f24e8c22d13a1054618b831502a24bca656c56d0d6205fa648cc91010932ae1188a0c99374c4c10b8908992b05ac012899e99232c341a98a6299172a7c1a98a44991310a421382a4990f03f45b5447f882618ac23f4c8181ee1f6631387d898ff479c0144c799b9e15b473449b39366406a637c0f7090931ae1e4831298cb0acc4de4219805203dc10c4c5fa23e31569ea90229893003c88c829514bd0236046800e98872ff44794c3d8d4a578261cca7713ae0bd45314c3792120c444de437585ce0dd4174473f8a5a1cfa4beca151436278c4be8a0a96af03f450d47478e8e2d5a056d4d9015930d66368260986700549ab4c2f84c230a69ea8cb498473bbc0878f4c983b2a9c4f184911551305e0e581cf1f912ed654d8a452b3a2a9a4dec9bd05cd145628a8bb4982b2cd4535959d168926061ac89808ca31d4c3284c118eaa1b02606c00b139530263be941098072d4c17b8b74945f05a45174bfd808e56e4653814907192fd65be851715512fc60878f1a93674f5488a44338866409a037c06f067626ca5f7c04b299a29925f4c28925592f8e1af836517bf09c41504bdb986e37b25ecd53725b2051c1a44971841e081c0f44945928a25c25e9c2a106c92bfeacb82a094cb0ba448482e70e7a1cdc4de814b14c92a7681093d5223925c648482e7042a2bfc4de48f392e223cc54e4bcb8a2e2a225e4c61311212f162488860976f11343a78759176d03de07b92fc8d07508c8f9868328712f0e71c8348978307247ae4bbfa4a2349a5ddca6b14f60e6c5364bb9a45e24ba5d9c0391e292ebe5bc8bad954e0e745a24bab95522df41ce8b46973f0214537835316992e7656b8a8907322b624a9c5e112a52e662f185e1219d2e5e87a8ec5021e3ce25c8c7550d7d2e2e01e80331d0d2d6e71e87148e8f1d1c08a81191cf52d5e794910902223ada592d51b0c090f8e302927907c528f651e8660960f39143304b01a9b20b320a7c02101fe053a398c5a10e612bf68bc917d0df645da57dcae715ae2b8449c893d136a2a2253fd11322221bdc8864a618f2203024f0c4d508b10f9e9b085d713c20f9c2eb87630082109c2f2960e93e73a9c1698eb093c32a641f347ad9d72407489c8a7d22311e8e169956c87cf4d8421385d70f460e5c1f383ff0f5a2084231850f267627ca3d6c4270f5a1e8e21389e110420b341f387a307fe118c22e80b314c214b44fe4a618ebe13cc2928a3da476341a4f0c4270bae27824feca7f1419278631989e122c63b348b9858911b64f544189035114e0b0493190ca93c318cc4f08ec71da616244b483f90bc620dc75587cd058233a474a49e18c66108451e80d707ce046457d845513c21d7c53049e18232035c1ff89fd13c245724fec11907fe18cc57e915522ca1bf44fe4afda7aa162401992e50e72178c7fb82c120f52bee1ff84590a561e8c4f0c9f313c20e7c4fe4a3da1ee3ad4841910321ea43f487c8033258620b44188839114e317c30290fb0dfa115487f43e7a6c22ea42eb83a70ec6109c330861f07ce081c91d91fb0f5a1174a6c82cb26ae005c4d247ad8c660b141618a3d0f5a40c48b49093219233848b147ad8f5a4f5481c4abb80724b92552c5e325c902d610a80b4951b0634a304a8b810a2d4c1a98a7494f3035cad949d18462089c4e845158a2a2eaa530c3ff018a490453c4a5d841a083c03946b58d2e1ad251ed10321ee26c485b4395872a0b0c1c847a3a2ae424476290f522aa1e8c8ae4a3595c22b9c5448a3b15ad013606a804c946301249ab4a2f82ce47c2514d4ab04a91eb69ea87ad12d1287e81793d522a927ee25285e48c6301ec0ed8630936b186415d4843890a03ec9dd4821a5ba287c87e47ad8bc6400a2fac5a329a90d0e4108342894705fc97c43dd806600f4742438b8c222d7a1c4c62708fd048e8df93d520d902be0578123147a123c5ce41238916124451a411b9086)) (q (ReplayFast.packedGroup 6 0x174064828904b62c8c16080c5008e08445108cd11eaa2fbc4a2890905d2536c06b820f09b247bc91b8d070e2d0846108805d01920d7c14482c1058a035c5ec8cc11885084602e80c9052a0b1475b93ed05120d7c162910f210a02dc18e8ded04221f5a064c4d701910a162c483f681930b140648285144a43a416291130cda44442c382c12172135488691050cde23046bf4285944a0b041628285135e2ff2142c2c52a122e12108c8351b723caa0d6c6290a6103265918a2101ae0b1406484d72a110326064821100ba096c16082c5008e2e1c47881ac84230174160825b008e4c1c0d6c4d714c9032602e82c126a24b6a02ed34916460b041628ab70ace01748f980c903c606b438d817f06b6239457e8af9188a2d2a0bfc36125dd032655b856700ba47cc2be856326b24d2459182c1058a4b640af814d050a5424064817f04220dd44fa4211801e0d6c4728b8682ff443c888911321724414885908507f2168c32240c9aa12003c05b8c4306ea2b9c4fa8cab157218840198055080220b49038cc72ba6379ca4a8ae117962f1a02ecab70afa4d64007934916460b0416280c5063a084456e837500ba54dc06489f519562ae43108033080220b49038ded198d0326162821115ba031402e8bd90e6a0b0455b856302fe4d24a8492d9029a54dc0af834b26b2003c5918047016e055c26a85e7186a31b456184c5149a1d4c8f18a9080bb0b04162804701924c8471c872d0e560d24a1c805c95bb035c162821105822adc2b1817f17260e3c1a5800f2692055ca848b0315ba2b9a581c2c108be0b141088ab70ac605fc5c9833d2a32057c9408b0307ca081c90d87371eaa4d24a8492d9029a0d2c9ac800f1646031402380b702ae32542f38c3518da2b0c2628a4d015e1d4c5484b038582117c1628211156e158c0bf8b93067a54640af92811eaa4d24a8492d9029a0d2c9ac800f1646031402380b702ae1d243958bad192a179c61a8c6d149a02bc548ca911605325622a84570e8931b62f380fd186b174c8c2919d1dbe2af48cf4bad85820b141088ab70ac605fc5c99349071e0d2c0078157186a2b760428add175a517452b4c35aa122b9a0bfd27707c232cca9b872d02fd08469ac934905820b1402383651532084406b953719290846007821101ae2e1e62190f522b645548ae8ec5157b00cc55e46458c8a20b25c2c0d711e52c8e9b086ad008e4d5a512c14b01ae4b6238bd2d9028e33dc1af4615858a30d222fc4d504c231b405b81e71b16135c1e683c705820b140698a210e661cec38b83c9079a35a469d8d5d1a2e350c37d836908be2e145128b870c2a2c8a6c5c7430e6619746c593ed1869362e3a187330cc209fc12f842b07cd0d8e1b18e629b0f178cab74afd95fa457c8ac86f722b92f36a6e82bc8dab1614b048bcc860b1b541829330959f4f5c1ff8ace9b0b58ec479852703e124d60e68dc48d07035c49a41ad835a1a0c1c64b1d9b0a3a5481b9031163a3fda6c2c3bd27aa3b1c72190929aff163434a4ceb99d63f4a5bfd00320722dfc8194d7b836a4bca6bcc9ef15c22b8c5e38ac6899f1cb419c84ce83570ecc4a0823702d2059c06481aa91cf4fdc4734d77816e0b3a2c7c6832a6d13962c78be4828721a4100814309c935c608795f898670a3461993ba9adb550ca714d67852e4d5a55ec6430afe2af42a995269ab70a540074d518aa654026a6c097240a1e3c453949901860e746424d4b852a3be26a3c76306c93516368839d26d12c0601e80391e192416230849b2ab9238e2c486411c5520fe06b8b0108c114c636d93d28a531c5447143b9ac020ee406b82cd0a6220fc2688529120a55746a0c49b08c5241606b9588863700a413b831a84231cb448242098422082269ed4c12619340e14b8d029453162c514487990f2100269bcf1720d6415483484751d3934d601b94b304ad2636a4d898d1909349e320952695a319ac008800326da1002547d28728b64d32322c3f10c890c3e1ff830e8b031d3c11685491106219ca3288cd10c6501404e86a9151e01e42c08da5027e2b42692d3c31a3f003c0974a91845a1aa40758549152207ecae54d19894e13549c24d1582e6009e11680270321344e0238043268118c62f9863085e7178c15740cd85e603345034cdb8b5a336a4bac72f12e91c4e1da87129a2310c44e74d0d851e003a685c07b06720872681c28d05320f9a680c03124f903de10780f69173505431788b899f713542304cf987660b3a67bc063069115d62ba90568ed704f43b54cf58df619bc8a54cf1a2861be48a24ceb83923d2a670cded21511dae1f680570ed5336e169805f2505336627585b899af168c13747158e5e1cdc38a4cd395a6533a5adc9410b322d6a668c28905820b9a666d11d237e190c8e04cc7a1864524878845f228d241e48392b8995732ac75d42ef85de331c8e285872385331e2bf8581238d307e2c38c1e9987530c66e4cc18e5a1cd48f684d90e291dce2c68772997f516c67c4cbb8c6a564a65bd121229643cc21f8fa69573448c85d90eb08be448207bc21502aa03da310d081211a423c22f90788ba744348a2914321de117c86044bd85720b22187c6ad097a132c25280c506ca0d84630864f11ae197c6af861f0c42174c9f68adf0af6343418795b8897b129425e875f28be198225ec4a50cbe) (q (ReplayFast.packedGroup 6 0x187232bc10f15121e7c4f7461d8c3a1634929882d1b8a481c00884091e463d4c47a83608c3b48fc7b0914b021e17669ec80c08b1f17642c745eb8e0a3ccc088870a8bb30a5c6b380171462109c2ec88c9266d17666a3923b0cc2187c4d2458f852e28c40e784f30b1e3cdc21f8f608b1f0a5c0e793ed196e043c292cac513dd13ce0e782971ace00ac51893ed19fa3a347e98f0b1f4e043c2f580c0839f0a5c51893ed19fa13cc7468f0b039e043c7d341cfa7da13cc67e8e8d1ace00ac0e78f8500aa289c7e941cfa7da13cc0e784211fb1073e9f684f30c3a3e5c14b85951ace00542d293bb108205e42ec8fad19fa3a345188f0b1f96073c7f58fa71fa600ac20180570cae14947ee809908de272c3c5858d0b1e024433e8fe68a4b0a5c6b38015277605e451893ed0b2a557422885251b0a318498946578e2e50da30ec29714624ffc2ecc29714624fb42798f0b1fa633f47468d67002a0afc7d38f97021e374c16882d327763e12279c1bd052e359c0158019002a28c42ca8cfd0842176432c82bf0cae134c30e870327764c4c3129375084e235c279820f29822482381ca3119fa1c0c7408f331e4a3c8c7a98f1d01361f5c3c3807d0e0b109c3b9470383963bdc8e590e12286454c1218097021e1daa32bcefb1ec2471c8e790e52296043c02b8657216a327404d4659884e33f414b8a310cb2204438145d9852e16542ec87b72625176638282971462176415f8703084e204668f877313dd1ede344830e8bb31c1414b8a310bb2448479990c50b1a025c234870b884e44ea2ecc29714620b343448595084e347c385830f0bb11dce08781191eb117662ec8c9b13da0f1c1ed81da8e171cdca6082e913e91c1614b8a3119fa3bb47408659057e3aec758842715823bca381d11103923cca32cd32b1dc5195e9dd82d11ba518d632c865711f11876aac83af02d9101e203867f02da57f4aac870b0e0a01ec90f890c8b3b10848d4437b8b1a34c21b6c58706da177c400433587861a94a1240518b0e19b4017877324a62e3c37986ed105a01444174267807a0fac336813d15f20ff4aa58dc50de61bb44168833044206fc09a88af27264fd4a3e817327d21a944098815102220141008893066a024c2ee826685b3162449a40e9807a1dca04dc0570b5a54f2028c43f0a7a088409a93f5033e4e4c336813d048a00f41f580e906f6178c2b08051170e16744dd405180a2026c3b340e98d4a0f0c0b9813d048a00f41f58813102a204440288cd0402224c901959501d2167431a85dd05b218722a1c19f0e061edc2a188df146e01441004bc18582437a5dccbb9039a072c7a14bb9978246725d6c66d25812e4e2f18ad0970f2ffc4699594920b24142314b85893650da475c6f90b0e23aa596caf90ab6307a591c58d027a19b469447738ee635f2581c1c91a852c0637d960a95f3161c34a932507f912c61b484b095bb50d46424ad18c924b9246ec8dd1ee600bc74d42e18c260b82561ce3d0e31130e39b84550986341a52ac9411af5163e1f8858e8e77163456844158b124992011c0230829133e2b68a5480b7083c02d44078e7a133a1c1c73b07050fce20383f28a5f083c29746918b1a1a42037c3cb00dd03be1d980ee93032604152449d8e9e127220ac015082929562b38a54924b0d4449248418496210255fcbb9081d2ae629380d716592ace78893d51e751e6e2ea879a952347a42bd8279062d299e5e1835e91bb00c401d8e88918323048318583209123062c28591236d12a616784a905951c7601a8401106e1e9c204801102b9024638e8ff11faa230474780912a623dea460cff31f52237438ec42d1d1e3ea47ea8ff30b121c74786810f14cd1c7638e8f7b15223f547f98589080220c445388c105820b147f28f991f9a178cab784571fd92a467ea803f00663dec0488e8e918310b47478ff31faa3ea432488c094ff160c53348dd91ba3fc2533cc0d1b3525b62c4896c928b015c90b48dd957a3f52460c5890066549c2f18f9905824f547bd48618b0a19049188df08ad311942b440919faa3ea42168ff10b063fcc321809116020b047cc886124c502467d4842d1fe23fcc32180911fca160c20095271062178c2f088a71f323f7c30282bf1f9a1bf42288fec81233fcc2168ff11f52192c244858311823c34580811524b6549c4a18f2f105a178c2f084650022024442c8f991fbe214c25d8fe8918310b47f88fa90c96160c1608f990bc6498c6938861914648a490392251e020b444398f868e3b4f547ea471788a21c72332c057298a524a322c8dd236501ae10a834500d518a69dd83e68c43218455f458f848a53fa2bed08500aa3ada0c8ca7f19ea33c2064c4d5058a0324023805d0a62135c0c845638c8615fc3d140fd81fa43fc87790890422322a07ec4c501fa2acc44b8c448a630d649778d5f2a6e084a0c8c2c50582017412d80c90a62163c0c8453197de32ca109c3590426267a0c8c0d7058a0324160838f164602dc0ab871b0a6206445538b4516f20d24337839d22210646042844d13a22fd42be849113f2220c44287ab23fe158c08f81fd01be19940c88a628ac730e465885628afb286c505897d13c61bdc21c456385ea12449508b088a6302142e98c3919620d2401381731612282417a8b3c8693299c50a4211a21a43bc1b490c08193) (ReplayFast.packedGroup 6 0x8d41e683c708ba12945104179859a02dc22f81e70fa2034c0bc40c3819a02f46b08d17079a0f24a6c8d4f1a86098413f820908be30ec01c809905e206f4061878b0f261e4409a88ad0f96078ca8b82ad1a7634fc6b2831f0bc2488c33b8d6909a2355a0f1c1e304c10bc6104845f05e24fb416742f19a86082413f8d3f2a2e319c69d420986d208241b48d3f18f62fac0c682f086d30ab46bb87d085e309fc5f5805504c20a146b2420985e2035c10442f186d20bc46508c3a86d334fc1e683c929b2353c13083690fa232d42c88d3486d30f2c1e3829912ad033615380bd019a0b22178cb0318f5033615380bd04fe0f241e682f1055a35846e382d3019a02dc0f38d2b1b010bc615380bd04fe0f2c1e6818b05a6033405b81e7039e36245778d72839f09fc16983c9079a2f3c6958d6e83170f2c1e39328819b0b3405ec27f04be073c06680bd0316165415682c5046a0bbc681939f07cd05e61568d1b02f23472177c3cd078e28820c5c7d1016e0f241e682cb29b2109c22e417984fe0f2c1e683c7063e277c6818ae905e227c205ec0cd18f6073c1cb827f04be0f2c0bc80b7046a062c1778d3b185e0ab469f8cfd063e2fac1f380bd02222822177c26107920f1ca58951f1aae35a409f858d24a620cc4578dc529064a3a0c5c179016e08d463d8261078e35940e2818b2962355caa394a513c9062e1308c291a7631ec13f83cb055a34fc0c5831f14d10ab614b94c682f305e461d41e399d232d2066c0cd039e078c61740cd88be073c0f18c3b2a2e34ec11a839704c209fc1e583c70b2a4fb495e8d6519fa34fc15f8d030b122fac18f8d17012e11a459b80cd1411078e22f8235079a0f1c0f18595257a340c5104235811a04aa0f1d51704c20f2c1e393d519720d7c13f83cb078e32f418f88e504fe097c1e583cd078e0a7404685d713bd073e1308d61039e078c9ea8ce483c700e413f83c9078e0afc7318d2d0b1233143f192290f22228ca4d94831909073e30a8c5a82f30b143e840cd845e02f61e583cd078e2c2459b80cd1679023e2d984a280fb3ccc088913a809f05b403e81cf055a078c203804f28721cac11a912123ea561c99e404f880e013c06b8f4a809f0ab486c807d23120d2c0b681cf03c6101c1b49151252610dc56b836f238e46f43358fd3027e06f412191c3012e00d492f81790f3a1e84027920710b21e3c25c80bd020203740478eed021a0bbc4bc8ad4811f01140474369855a43640e7807d23120da456b4437a8520064aac4407880e01f48c481cf055a43640f18fd302da2a2467581cd0392012456b8b9d073a0da4573915117e62194a1485290e2a0ba46bc440780fa073c0f1836502da4bdc5628fd323122a2467581cd2382448459789f487e32adc16642ef863a0cdc67041e3855a43640e7807d2312091c02581e32a6e45441b48ad702be11c20f1c1cf257a56b49a482ad21b201f48c482ef22a226bc1b483f103c60b321f8d18923821c6c37d8b4a85df073c156807d059a017602e80cf2a6d0ab60e782c11e960bbc77682ad2242043c68c89ee855b0bbc0e782c100fa46246758eed055a3d2a177c00f039f0fc486c82ef052a3bb40e7802f02ae0a24854805500fa46241608f4b19d617621f8c2ef052a3bb40e7816d23860a2485485a300aa448403e9189054e0b4ca9f8da70fa6483c90287f9236211448e081cd080e114c7a542ef82da470c14490a9052a3bb4890810f02323d2c8dc82c121b20b4ca9f87d3240a10da0e7cfd309ae073a0eec0d30191073e7e982951dda448403e9189238e352c0648f4b021e073c26a91c10e362c020e7c07d2be60a5477691211fa6352c0648f4b021e01f416691c7009646240b6834b039e286c37d91c103ba0bbc2988a0913ae021468a8a1485df28341cd8a0b07220ac4ac38a20839f0a547768d4b01923d2c890810f00fa471c8c481cf14861bec29691c0839f052c0de807d1a96032416682a7052a3bb48908f4b021e05b417791c723860a2485485a3048246246fe8df90d6e1aec26591bd09aa0fc433591c1177e1bec5308a390fae1ef427684eb292a185c2f6889280fb0afc03e8d5b1dd901f60b684f32152448414482c51e96043c9b0802d21b235b45789121021e00b40e7807c89e70b147a5816d2242470c02a802d21b2043c64e953e886f1fe422991b0880f00b408780b721b231aca9f94430179073e02b841b235105b667e82971ace28c400a80190056073c0b68eed1e96101c15f912121b231ac08780bd0f16481c21b915118f242a404d859c886f0a5c0b6858f238e28c47a58cfd1dda101c890810f1ace00ac0e782bf18d602f43c5813509e610dc9c9458f852e28c40b6840704c2134c2c793370c6a118a2c7c3b506c9153637d8aac880f05b414b8a311e9633f477681cf27da0ab632b912082f346f41f8813f17f105b667e8297146205b474081cf1ace00ac00a8ebb02f20afc7588097293610243c5854d24520ab416893bb13e505e667e816d1d760a5c51881cf27da101c77d817915121e7c4b8858f267a27d47418d2e8b1f193c8fd93d682f313cc0e78d670056005467e85a502f20c745d68ec2880f05b467e84f3039e132447e8ef482db359c00c82970b2a163ca40861d080e55640b68b2106c9187614b8a311ace005400c858f18f2108427981cf0056)))) (q (q (ReplayFast.packedGroup 6 0x91e41e849b048d133626b80d8848f03641238ba109b2118a123c0d90b8e271c26682470a3200e429b853515ea072c28d887b2a9d171e12385192c52217c41983fd14011466607849b1079107e314842b1801091e06c824709ae30b2123ca2b048e107a221c5370a6a00f42c493e2848f110c6258247188d110e20d8a2a883f109c62e42478c6a499a0a6c43b1bb5049e20d8e1281b3091c09380d900661adc0a68453083e397432b8e28883f107c2c68401106621ec416922d0a6e14d433e85191c661bec2218dcb058634ca093c247029a193c093841e81b3091c0a6864f083e0364093cc471bfa37bc2e384531bb5036606c8127048e053432e8e5d0e06327c0648cdf007e1b32381c2471cba053401e86cd8cae1b3232ec41f0cba00f433e8c210852053232ec12701b2053432e8703019210a45eb4703829a10a45ee465d829a107c01f867d0852308206cc41f0b1a091c3278c6318ae0364b184127824e034c327808d17a1049e0938247029a193c03a865d188e323c0948125008e57bc072465d8cba00cc0a6841f0d6e195c33e86cd88a638a233ec58d0cf91976654865d0996394a32ecb95083d049e09380751df1049e123814d0cba00f435b81271842195c2298c0a8d6f107c2c6864f18c6315c33ec8792c6119760a6864f188e049c6004657aae210ea123c14d0c9e107c22b845118c6311c627843b108e48b442f882d24a630b4b198c52829b303c0a6841f1402161c3278a2b048e291c01f8656848f05343278a2b1402107c1238b310066161c32bc6570801091e3278a2b029a107c50082471742494c32bc82d245a10ec22a89c8848f193c515808d0191053620f8a010b0e193c5158af5181e2174b1889c710ee21ec9168833087610046519253139200cc5238ba101562cc412380c9029a388c007464f883e193c500865d15ea1bdc32b8c0e8cbb193c20f8a010cba131c4e3465d981e00e4b17464f8c9e109c20d84291bfa37546fa8c0108ea3522327c65d0836107c01c867d0c9e386a33ec58d16e200e4961882d106620e443d94bb1c0e1144b188e128cbb106c01c84270852385c7328c1b258649c43144659905a156420646578a6e14d49bc8c988c9f35f431ad271297518c652380c91741107e7388d6b0c6a2714318841f184d18c64e286351c062af431846359c3e193c6138657107220b4701863507fa31a232bc659138918d63278c270c6a33bc4e281270192024432b882d10721966a5d842b1cd5195e01e92c28c9f14ec29c8057081a20e4416894d1c0518d69ea8e028c63107473546298a7614e4b1246178c3a208460c85f50842185c9ea916922c2458c2c582ea8c3b107430acc19156617d408786150c2f40c481995f5207118569ea916922c2162c4a245f59d8e17ce9ea8e948bdb0f5cae284768bb308bcb0245a588420b1c21683e68b3b162c9d882548b1f47b42df8ac28b0b09f4a29453195fe0a92290c187031a1482294c6df0f2d13ce7bb803d209913b6344871a880b2dd45b78b6915522c5c50b8b7d14ee05d41e284048143028431844eb8142342a268c0a1117112ee05085f28973028447c44a38142231211fc0a1047d0876050821c814b0284052420b8142082a0edc0a103b5039605080e4817f028405f407b814201ea030c0a100c1125e17b8491132111c69ab80150c5111a620d84588683145c1138e192546075a0a7c0a1068200940a7415182a23a2a22fcebb031a3e9a203c2212b310f2600b83c8879b0eb415882c907970a2412d825904110f260128c648273145c09c43c786b22e8a013c2bb11062334309888710fe145c29a875306a2202435281730fce5654a3b9209039e009c2d185c50d9a2002185c0190616267a1c6d5dd16190dde07687d886d31be4596427783961c72125c24b13ed078e1bb827703c50b1e3119437108509fe43093e12529004e7e082c700263a1c13f8363958a4c1a178c5890fb61fe2156c641129509fe7bf8fcb0b123e741568fc90c8609fc7b585f519d109fe7ce8fcb055a3f243218f7f0b1209fc7c693cd112a0bbe91492071e0109fe1568fc91f3a3dfc2d18fcb0c8608e413f42ad855a0b1e7b5803f19d21f2c41a92c31f950ab60098cfd1d0d004e7e58f9d00262af47e440138026109c7e240139f963e749ea8f6b00662b442f18f8d002609fe1608f0480273f2c0198f9d15a217847e185e31f1a04642c488db105e2154324849708ca02cc24488370f2620b442c80b70026214c25d8fc684c31bdc6424235851a4c4a104c2b1186d079e023846283c70ae415b8a32839f0f145e441b185620e3410788e681eb250415880f507260b1c0d882590052062e13989bc82f344e487e94f7227904ae2c58585228d033617a80df0479030e04c876e817b23b44f28a4881430284a4b818a8143525c06680c3016e117c3e881e7041202841ff82c5019e02f409540c3a92e030a095c3cb078e36246e486432531030e061808d019b0bbc05085c10e861ccc32e40c38142170413f825f079a0f1c15183e7025627b205ec27f039e346c6338d1c8143098405e80cd018605e4696820918b600e47318363014202f406680c302f20f246e383c711e6098405e80cd018605e46968e630b120f341e494d91c5a082462d8099037a10220bcc17903c6082605b845f1941078e1e683c929b2) (ReplayFast.packedGroup 6 0x8e632194a70aa6257a0a1cfb11f7e050c3248f9a8287050c78182391f160b04251423989460ab47428fbf0b12178c30188a324523e6c11c8fbd25ca489416882d302763df211ccfbf0bc6162411c8d27244a0b4443942ad80663e6c5c98fbe82870ab47de814308423eca0a1cf9b1f7e050c7428057022200e405b84890b124b0c5688cf308c6254441688310aa6143c41c88a7292255d43024143855a3ef401c80b70912320c7df85891f3604544b68f8b24b64b944a889431e5e20b441b88310aa615742ee85df08ca002c04988390f26229c2128853018218147d98fb9044e1d3c20884dd0416137c0a142ada89220c445384eb1f7e0ab47d7926101223efc11c9449106e1f3494a85571ed113ae742811114fd0ab6a248831114e39847c582bf094508e67d886411efa168c15682391e050ab67d88f7d055a3da432082c11f361b4c7c544a3a7aa3da223cca0b13c6285451d8a1a875b19b45c74389a2961af48a3437fa3aa1be48eb433f95b22e6c570414b8296548a19cc64b0c923d7a18cd3470b261d7c58343178fe628ca18ac2cf05960eb40f2940285074a1434d423f8522505210dc6f70dfa462a03ec77300f907d65f89026832b4c242fb84e70d0d05f60428c15114a2ed451d8896829f112c282414d821e57d2096c9ed05620b22080c2b11441031e2f8807a81430d64007408d8f9e3012036c14d02fa19fc0fa824d029e01b406384a280db1c340be814d029e0b141ff810100da07e419c833f0d6652240f7808d253a2a6458e406d8e1a1c440a6870702fa053c1628699011a19fc12686271c9204b419b80a1054210bc1b2823f00d9028639e83ff01421162096c08d156a1cf41ff8347025a4a7a0a7c14f0e22118a0bec3af2945053e253814d8e2205f4230867f03ea1c343838d41029a528c18b8a8f06fe009423c844f0ad606520a6c17d0e22118c2528d4108c219fc0fa870d077213240a68609075e0c64012844f076a08ec3f9814e83b7111c1c441ad83963e820bec3af02f905363868707049a04b419f814c82fb076c33f83190a86114c161831502fa00843868707049a13ac0d68283068e1a6403141ad8a8619fc22983150e1a1c1c12681ad04361ad2275c543077219fc18c849b076a0c540be802103ea1c34383824d09d647f42a54283825a0a0a0edc543077219fc18c83b5062a05f438882c503ea076c2a78271004208ec24d80a48a9f114c40182a083b70ee433f83190a86114c1da82c3062a05f401081f50e1a1c1c126859303b6018c2bd81f9035a189c2a5c23b0149150e33f8319076a0b0c0128711295e0c54162870d0e0e116451e854303f213ac19f82e903de27b45c445438cfe0c643888459295e009412685ef1a0e18ac35a453ba7aa40920b2d1d320ca45cc7f191b902ca3bca0d3c1a70dae14d2290c3ff018a3912002c0050a41073e00281ce866b001419a4051800a014229cc0050a85099e0028266828700140a14537800a32ea29ac0052601146e002939c8a3300144e044cd800a2ffa25dc0052ae512de0029476831f00140c74443800a4e0221dc0050f7508060028200883f00143bc440d800a1ee2205c0050e510a0600288a0848f0014449420b800a22420ffc0050f8107e6386870700f5053625d86b4825304a44989018825300fc01d8f9e824f175c15041258c4a32b414083e681b33d5c3218f58819f164c105857a800b04942108005048e26fc6ea8e1b01b2332c16280cf1b6e324c20f812881b3001406c814d000a375406c8ca3105a2164b1484d71925049600281271baa04940028127081a332a0a6c4c91c1d049e093841b181d049e0fc841b1632049453e8a46824b091c1628125024e303c6d98d8f0876102c6f781cd029a352442583d11036544c6fe412781b2134c0fc84cd03fe049412382c5000a12dc2218126896f2b3448d8af5174210f62c1843c888707e40ff8583024a091c1628005019e106c6498db71b2a10f60c681cd125507fe0ff8246883f1bf422141ff9632033c2298ca51c5e00f432b8e6483f300140fc8c0708362cc20fcc005084610a44df412581b2091c16280490d121c9c0fc81ff0e460d2c72f817b0582049460d8bed17f6107c5f08be71842132426b85a30f3a1fc444a88a30afe178c3218c1317ae3004a8a85c90c0204fc01e9591073e0572092c4b7087a091c06c804902f613240928d0f0a323422092c02f0a363994727962910be049228dc51918de356228cd62b1b7112de12380d9058201240bd8df519fe352469185631bf912d62bf956c887b091c06c82c1009205ec21e80cf087632946388c7d18ee32a42c186430f4510f606c84d7174110ee0678c8e883f091c06c804902f60b045f08bed17ce0bbc610440daa62385a0a6c14d181d04a622b8e12824b20cc96140cf848e011c0648129024a033c0724005800a107c20682470876114c712443b800a107c6f48e530a7614e42c4843b087a48b432c414d848e114c0a68dfc883f132406c440d981e091c206842d011a2c642c194bb107220b4651933f0c6110366078b31006618a441c882d08021624500440b88ae091a002c40b10b620ec0028c0f2976107c6fa440b800a58a42668c8e800b14ec29b8539081612dc25a80050a31102e29d853910b6217c41d8833081610342a585588a3300342a789490819)) (q (ReplayFast.packedGroup 6 0xe1c03789fb059601ec2f886ad15be0d92037c017008e012c07783ff059e0c54020804307b61d7c1dd8385024e052c9e3823b094201ba093c1271a8d052e1b280ee8237012c023801709ae132c26a8599032a1182078c46b08c60eec15e811b0e121c3c26840ef808e201c02580f10912011c167839701de24da078c489008e012c16582a7059e03bc93b8ba3074e28d2077c0410096010c023801b002e0a7415282710bae175408582cb01de109c23540ef859e0b2c1c38adf118612a43b2404180821ab40218041009605f4150825f01e2344c1a580470056006c00c8017002a055c16782cb251a0e5c0a582a706be33e41da83a7179a0ad413a82e309ae135426595eb08c615ec244866703ea07cc20d818101de13a40f28d37063e33748148e931e1e40ac23a902c863f216c42f876d106635f4822904d2bee413a0f2c2550f9222bc04284b1182a1a5451d81e483eb28544e88a85010a249450441f398464f540fa8ea083cb29d450a831f167505f602380f100820a440be94150fe6005c21389a482fb011c02582cb02fa17dc67d417d81e2011c025801715be0d7a0b4c01b002e00540b340f18082012c0218047002a0a7415285b3050e03c409781f325b61872078c0430096010415280470c2e5604020804300960a94023861701e204c496d40f18086012c02082a5008e0b3c30b8015053a16cc14382cb05620a9c2eb825f01e2118c244816902f903c604281e502fa55fc24888a48083012c021804701e20d8416782cb074e0a9c5d19277008228d424492dd253627ba18fc173031d03c61ad933d0096010c023831f01e20c521adc04b008e010c1ad83e70fbe239430a431f808e012c1658043281a0b3c09784d5099632fc230849f2ab90c1e2e7897a807f2d445ac8ab1153d00de183803f006e3d1a183cbb320910ab64ad8a4b1e2600d47b640e98cda00e41f5888f027a03a4929843f075a14f441681c50e96060c09a853927e909763979610844312fc4b2415d86ce4a4a036d41102ba3e8412e806d1d7244641109139051a0a5c8438a8d21f9097612e8fa102bb132c0ae425d80da3ae412e818d21fa0c1c017815d28220ab42ca831f156e0d841b2913d223220b4796831d026a4e4c89d90ed06d24e3c9494307a27201b411087ac84bb50440ae84c900da3ae4017913d060e20dc3c482212272108412e431f82ba0c1c264913c860f35f488c41ad8b2e2ada0aec06d1d7244d4183913d09ae134c7d09119226e00bc09f94110b2e0c7c87e818d06ba555c7d0815d156e06b21aec06d1d720c1c89e84d71f420c7c87e818d2822088489c9119051a0d7218fc06d060e44f4a08822122720a5c1564307863e0c1c80e8ce922310c7e344806d044244e418f8fa1090313540ee8462860f1f2c41a806d1d724bfc88c42ad8b2e2adcab0425d860e3ae2036cc4921fa12047d09119085a44e403690ed04ba44f435e83ac84bb43f42408fa100da50442cb804504ba155c156406d89023e84a0884ef227a01b4a3c44ef885a141489c4481890210b489c9411001e0a54282435da8c2421a110d1191d7200cc2e083eb1aa610bc6dc8543105a20dc4198831026a1e9c45788a70a963e842a7868909de143c1ae90ed149e04f433683ad0a7a4fd459180e900a21aec0c182210a710d766dc88370f1220b442c9207069600cc1f5830117d215648439135048210ec02a9495027e4924a6495d30ece01fc06f822906b913be2e0842f0a86446475c8db9105a216441888a70a963e842a788370f12481c1a58033226e14041808be90ab2421c89a843b00aa525492494c92ba601fc06f84ef045225e2280d1371f424464876866d0a0203a22acd28717d20c746f690868a9f44642c1913d09a6153c3df91088a9f44dcab082c12276361c85f454b8902132c89a91191d7236e441988af0b0619ac26a91370a021a522a1d1191d7200cc87e8db9106e1e9c3c485431f420634955807e8a8743f475c91191b7220bc3b68833115e120435e921d0a02135489b4505a9ee43f2156c2ad210d10ee5ed8db8863f44f489a842d22320c7c52f813f085a3ae488c803d07d6165414b8421156e4494796925300ae20b441b8a370f4e42fc92f82bf22110c7e88c9135027e3ae43fd90fc860f53e489242ada1da04f418f83071d7200bc0c68055055a57fa183d0ed060e407418f911919d21f0c903892f08750c1e14c91390b820d2c12f82a321da0c7c88c83070877108c892417988761fac16f406d852a43f40368299052a134c0bc406d85320a5489b8179014e0ee40369621221207345bb45018dee44ea069c0d31a4913aeb1f87a91961137634f86cb0d161d2c0ff88ca896330745da44a3877623cc50f41ad835a3cb2215c3b916f91096070841e867f2b3c19f4411976e1522056d43701590e7e8cb86f723250ab69038135184a50b2131c5010ced05361cf826282873ec47df814d02863edc15684571e050ab67cd82ad1f7a05340a18fb708a215bc7da42ad807205340a18fb7055a3a1496188370f263e6c087845129c23ed2156c14308563eda0a6cf9b1f623efc2c482ad1e0600e4200882f10621db4453814d1f7a190c6ec414d82863edc215841d1d0a05347d942ad9f763ec47df858902863edc2298fb509460b041628f8b1f5e1bf425885b919b23eac27495351f71) (q (ReplayFast.packedGroup 6 0x2742b9867f051a0d0c5c284c904b202c426984d701e2118c53c80f705820b1424292d50e5e042c07e83e116c502c656280c500d6109c03984210b261a5c04e40ad89ae109c53c806b015a0d2c2c98ac5018a175c210842700e6027433f8b85085a132434485c1010a1b0c02688d101ee221c5c0848509a6042c34b8a9d080a16a44fc8b56815b164c56280c500d610842138073013a19fc2b98d55170a10b42648689015a013407b89a317462b7c5c0848509a6042c12e8a9d18320e9c2628a4d06a20d72056c593158a03140358421084e01cc04e867f1aaa2e1421684c9009a03dc4d18c7f090902760ed879a80e710b421384c900d6175c56280c500e602c406b84d7017a033c092879b268e176c375877d11ba02740568164824b033c05880d5019601cc213806b0bae2b14062867f0cf209cc4d192db0a29033e05880d5019610b421384c900d6108456280c5051a04942b9867b019e134c22c844f14ba1422092c06b051a01cc05484270bae2b142c989090efa03be510806c819f15cc33d84d30caa1162058c4272ac101ce054806b00e60ed45d18297059101ce03580a90ba210b421384c90bae108456280c50b261a6c26992fb0cf6118c22c80cb01aa113c27c85e7041a083c0d980732472062c14881e5181102b62ce9563209102a6269842d084e13240358421158a03142c984f108c611642b9867b0cfe02a41618a83089e142406a820d041e4dcc05840ab8c22133a035c4c90842109c0558ac50b2601ac269929d0b5e085c98982690b62116423180b305820b0c06780d5015a04cc227812703664aba056c0ad164204b41b28b88819f4cdc035c5cf084e02ac2168ac5018a06e42b9867f0cf203bc1f381250b4a01ac04780cf18c21d7c2698a9908b2118c05982c127921a0c25140ef89a603ba0fad1ad12a64122077c421084e03bc0fa81b90cfe02ac22c846305860e1454140ef837215cc33f8421084e02ac21684d308b2118c0778445015a188c297839481df0b0c0778a828373173c21380ab0b264c2426984588267113c4bb89ed026601b2055c42709a62b14062859303f215b42b98697042e18cc22c8463070e02ac27c844f037258f457d41f98b261a6c26984631462164c18c929d0b5e16c40fc82c886332b14062831889e3109c2e8882a81df0f9c95282c301dd13be0c1841e89d33b9c0c68fce89a3184c267c7530ca512f602c8eaa897313a4482446b88d60b2a258cac5267910e699e8438895b15fc42441d182060742254c2311229127e35283511821121e8d68e6f214511d62cd868088b7123c964443f8c6e1bb414044398efa01b204ec5c106960a4403687f313b6280c04e8a04880f1214229848687e705cc28d43db8f6a20745d2939127690eee778810f01b10ec62018b848243061c09043ad8c221d6494b43878bae16946a3923a858f12941c382c91bc20b3c1c283ff018a175c1b283610ec60f9446b82032be20b1c66a4387870a175c6b385951462005c25285d7070d0e7e2b9830d05790e1ea6082cd06ca0d843b183e511ae080c30f95f10a420c34af14385861e03be07786250972175c6a340ef87fe03140774383833e1b4429a435d96820d7459d437796ea2d1c5548a1716fa262c9fc435d953610e459a4317a6a20acc18b435b86ee294a19ed40f28750cee1a88406863f2294042431b81ae0ec218ac51f28610c2e4748ae505bd0c1e24d806c85c7178ca5382ef11450b1e18684bd060d0a7653a8a450a2e29ea139c29114cd09361cf9198849316842d190ac846b2d541cd8b46803b00a4139801c842b156c19540cd892203320fac5d7058d07ce2c59262831700540c541eb8066379a0f3c03912d90096012830a83cb165411a40238042008a02dc579099d011e023805a81fb0e5c07e41df84922a420ddc03d0d2105fe1d9817e832b0fb433241818b06349a0bec24d063505a631f85368297250439f41278d8e13c208dd4d518b103c622284bf18a2320406a845a81df12943af8d3d0cc21a5c4c240c79a5e1cbc93b80f9145e1b8a03dc4ad07e501be518865e8087428c49791a480832d5454a8a76803305a426a80470ea2010c037842f0912006c02584cb008e0b2c167802b00322414230945b29b201041da8be30a622e22020c2cb29b213a4153804106262f7c51a40419216317c020901921d6446c661888880df106c0f3404188024f54416901313d6407a00dc0ef0082012c0218047002e006c037835917be0b3c16582b102d2109c078406f81de0d9426a806f0e7a006c0778041067a0bb4107804b008e0b3c1ed873509a20b2c15a801708c2113c265850880df03bc0258047059e0f6467c801b05960ac40208019002e01bc39b8383018e01ec0ef81bb0a061182063c215117d01ee176833b00c101be077804700960b3c02083db00360b2c15a801709a226942448047009633e4098801b05960ac416582a71469006e077804b008e005c03782cf05960e1c00d807b1a2627b456f83db018d01ee0218ef901de011c025806f059e005c16583870036042c03d8749062a01041ac804302ae02f40938bd304f2046a093c35913aa276c1a585c129fa280a00dc047009603bc18a82cb0082010c00d833d0d621acc0938359054217543cd93092b1207aa093c06f1a2627d2037c0ef0096011c00b82cf0596) (ReplayFast.packedGroup 6 0xc210865f00da483c0038f47000a46dc00f91b70afe46e200fcae305a201b400f9049008a458c01882bf237243543ee826b021e428c1458ee68063458c036918307a22d54467957e803f0b44639961b0f8e1f141e787f50eda0bf49e685cb021e428c2cd8ee704e2339c94c9162800f001416891b700da46e4907801f15c6017c160904900620a3c85185a324ba225444f92070f9a001c444403180be0b0c8c182c12092001415891b700da483c8dc857f05a23b9c0188be5032e1f143b685cb079e154c11a8a2880bf46dc0368005241e2b8c00f91b90afe0b4486a8045209226740f94045852a0a24773956d2145007e0368005241e458c00f82c50582460c6598aae803f01b400f82a515e100160028044802b2d1c5548b7d06822dd2002c003002a001400f898080872d244d4401f8846000a00ac06d241e46e400291b701a601141e78015052a0a2477390a3003e435416085411e8d007ea8a82ef0fe10056069806d22c6005400f8ee7021e3d1c06484e91871007e8b180d300da21cc02183e107be02b4658401581a6285a002caf100d9000e0368005025a001400180d300da27d400a806b061d005621683e7000a000c9dd801f0bca023c7738633237201ac8dd80150aca165482484e7006213943e388a70371005603592b707ce001400193bb003e00542f2808f25f216cc8b18ee7234a015c31991b901a6031402f857b0bb625743019049013622aa02fd1b9000a000c1cf90d526ae178c4ae9048800b4f1c0548005234a01b402f9163052a0a6c9079049236e23046d2889f0f9a169a02fc0050006017c0778043209223048d291b70b4246dc036920f023653b47e784d7237503be8d2805f236e0d2c002800301a601b41f083df19621cb410296032092230412987c50eda483c6d2405f8696001400191a500da04ec85185ad00be03bc1f083df015a13aa077c299209204cc09d90a3069649dc5d180d300da0e9c0778fcf0032329c0b59427196103be120803b06ee54b417a82d308f1010e036887305320b1415f90a3237246dc7a3826b21a900168d28ee700ae10bc002829722c6010c3eb809b8f0e045a021c42f0bae001414b916301520a348518ee7234a01b4021809b063a435415f84ea8153000c022c0d301dd00168dc91a51dce015c03690490b1600140879216800b46e4824858b00da3b9c01882550f86481c21791a500ae3d1c02282c321aa026c851829122c601ac8dd80050dee46d426a84c71f9e13a43224005a37646e416190d50bc6162c0368ee7006209543e388a70f8648a4300927f05ea0012022d1b92092162c0368ee7006209543e388a70f9220643e19207085e175c8d280570006034c8c182c91bc201148b1829100d6428c8dd85ad04da1be405482bd06ce0e841e78a208153162c2ed860105ea390a022c58b00da00c412a87c7114e1f2440c800307a201ac8dd86f907420d9ca7285db2445000e03682d1000601148dc80a9052e0a5414491b7241e3b9c25a90a2815302a40078ee6815301b4096800301a601b45188f47021e27ba022c00301a601b405481651e8e0114773810f085e458c9ac84e913a50116054800300da01149ab812c82cb458c03682c1058a460c65983d115b104b632f8af08153458c001943705a2469406980c500da096412d80a9051a0a6485183c9062e3b9c13287d3240a1fd409682c1137a0b9c48482e9090e083c261412d81a601b47a3810f10e20be208bc0d300da070c7e780c929e63d1a054d1a505a2000c8db85a100da10bc14590a304ca481c44a925d2371001616190d50ff246b416190d508aa09848da4003825a412416891a500da46e42c5800322c60014686829b214646dc907958e800b4694773842f17ca0a443e1958d2145000e82491b90b1604b40d9943705a24694036800323060b241e882530f861f243e39207115e20643fa826505f60be4851920f05263b9c02b94f51a02041c08b80a9030e074c8dd4003869641248dc858b025a06cc16891a500da0b0c86a93510bc626740028ee702ca0a4c85185ad00be336c001952c82cb46e416190d50bc601b4a5391b6800b46e416190d50bc60e5c824858b016e46941f6806d1bbe00c402b8be529ea340490b87c31f9e08a40c38107136e0784002840d134e222c0cb959b154d04b60d980b7209246941f6806d1bbe05948b1800f1dce00c402b842f237201ac2c591bb17ca04b4a7a8d010f861f2408381171f9e061c457881903a60e5c16181e121aa178c4db80051511074e7e79049237202dc0368ddf23060f4437c83a50742067c265841f23661ebcb1381d2837336f4ac581f482cb0d940dc8fcf05a246940369049001e3b9c8dc858b17ca1f0c90382650f8a1db4afb87cb0f0e04d401883cf25ee31840cb8647236e428c8248ee7006246940429313269e53e4265914f14b205920dcc00f1dce46e48d2806d2092162c5f287c50eda57dc8db806b23760b443e1920704ca428c09a8361063a0cdc9c9914e836750dc231878108b9059633b91b28267162c8dc412da42e015c21091a4824f273c42792c6824b23cc1048a2081fb037c17a92e681ef2d1c9e08b6e81e30fc416440cf8efa10845c240bd86e60ba2058c2010fda0b82056c72d2c19027624d835a80e70a5c1b2406b8b2601ac0568297158a0314210842700e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc6158ea50482168c3de85e10125016602e8e7b1dc63b7c07884cb0992004c73a8ee500b21bdc0bd8eac81e33b7c02e8e7b1dc60ff441888a70096004476e80f11dca3adc3218dbc81e33b7c02e8e7b01923b8c1fe834b0096004434484d7002639d4aa38eb71062229c41b8793105a216432194a723f218142ad81130e96236419740c980ba012c00885831d8a032435e8ee509ae134c26480131cea3b7409f8dc48193017473d8039009600442c18eb701923b8c1fe92e51aa220ba064c04b0022190c771409388a23b6202ec02b03ea3a5c77184a70192012c00882c11d6e3ab43218ed717162a92025c42700573b8c0fa8e9700ba16540258ebf17ee024c1a5806b052e00ac9f68ee501e239ec00985871dae0a9c133409380ba024c02581f51d2e3b140cb81c517522a620e2c1f51d2e012c049805d1d8a2b8c0cbc28d0bae55fc4878040825f154c353404b8096024e76d8eb70c923b8a025c1f51d2e024c025805d144a175c097405d81263b8c00881f51d2e3b5c0e2803903ba39ea025c1f51d2e024c025935726923b8c76b80111dca017473d94491062229c6de8edf032e3ada049c09300223b8c76b8b8b038b3b6c9618831114e19043538553294e3ada049c06b1dae2e2c10481f908aa3b5c5c58ee500263b8c76d925303f210c441b87930412143c5fb8e7b1d6e1d1c3248b7b01824b9404a8093038a177c106840d10ea235439d84c71db908367718ee500263b6c76b92531062229c1048b8b105a07e475b86490c0a1bcc97285df0bba39ec3a38b7b012a10c442c850f17ee131c76e94c92492138427e886f048d07e67718edb1dae07e476c42099dae3b8c76d81f51d2e2e2c2318eb70c922a941608eac83f3378c75b41f5a7aa3b5a0f9c641154907861f58d3883a754cc44291ff0679070e1e183f28377408c7fa9025203206ce3208de6832f004455e8643007202dca958ed908a2197c097c747025e285a0bdc4b90a3900468c391a10b1206cc009817b1e86065c5dc8dc5002210220cbd18702f63d0c8d094570f2605ec7a1819708a2464404c910f08de10a4770417ba34206cc0099187007a4b0c41b87cd03a6065c22b919d2342461c0d98013007a4b0c416922d08a6464405b817b23460b04869893f0992466a0d9c1b3234206ec7708197158a03247a1841b230e463402b81c32bbd06ee2148197a30e065c0dccac5234206ec7a180c90026461c01e81b883a751c482041bb958a46548878ad3022a197c50b41b98582334c55290d280a306e40288ee10376356c8ad41bb83720144770918724a620cc457882d240e04fcaa585e906a20d8c84e892f084646320dcc58d230d01468c3813f0ff6456c0dc80510376070e087910e80a346848c3817b232a01448a68c2b213a1ce488741bba4a620b442c94c9106622bc41b8793158a03040ab8c170bd21a8c2398a14837304fcaa59186836741049ea9186832f4f54820417b894e3d0c06480130b1a494c41888a708ae114c8ce9191200e46820bcd0410d0240ea039c085069e2cd2037c80d113500ae0248d66802f000c9ea865f278e005c0bc9064802f197c035800300e64f1c319817b002e1be459280390b6e01bc01b40178056197c319903d0026005c160803d154a43420bdc65f0c66419c0488017058200f455290dc82f301bc00b4073805605e403982ce82f3000c1ff80c902f24f548324179800605e41ff8455019205ec2f080030c6625a20bdd3d520b505e600183ff019200ac32f93c70c6601ac007804527aa419474d80331649010e37e8b248057197c319817b0056010c4d5806b01b241948308e9b20ce484c6de88ab106a35f4001404380064f5400182c302f618cc83289b1201100ae06c817b278e0ffc0bc802b059601b402193d682f305ec001906513560b0c22a8179201105ee32f82c5002d05e62f1863308ba0b144a38e9a81b34f540014045808a0932015c02b00e7005c32f402b967e197c210846b05960acc63094370d0613d200bc01719fa00dc0398c3302da359c01580030c664b942f1806d058e0afc83f8d711d5d01ce00b8cfd0bae11c200bc0d9002e00ac0018c610bae18cc0398a9922e6169427f92e481b3175c9ab40379e8e036478a8591006e1dda06cc0d91cfa065c7ab8f4700da2af47ac40d982f20a5479e828b00da065c0bd93c701b20104abf8a87174624a405387e482f305e40cbc197052e05ec52b4197832e01ac7ad4197832e33f473e41979e8e3cf40cb8f09195e10847a7419791e23d1c67e8e7d006605ec78f8055188233f47a3806b1eb6163446d8e7c82f7201c784846302f6134c45e8085032e3cf43f2818d053239f20cbcf47052a0a5c1448e7d1eae01b46378f1e82f722f47a3800f1cfa063479e8361063a134c7ad817b1e6a30ac78f843b1eae10847a7849324a505ee7a38f5b1cfa063479e8361063a06ea0bcc06d0cbe03645714165878a05e209dc60f15ed04ce06f82810a6a1fbc19288e8825b16842d190a082371ba48294117943628542888a1281df05bc0b8877481a72e8c1da92cb059a081c164921b009205ec59340ad84b2096c13883168153067c100409b87fa236c73c408f9da63b1c25e8e7880bf45d487f864322ed01162af837e8063190c571401faa0e01b200cc7d72859001e04b8a191b05001600c86728007) (ReplayFast.packedGroup 6 0x7567558e791d8e178c01c857725c9023e1078eab1d8e39e472880970bc6090c01c858907fa2aec3b4808f16f620b44188223033e48a44538d4d03aa360c64287af05ea037c309874d28024a9c25b866d05c216ac0f0420f9cf23aac04b85e31d8e494c55d8b7b105a48a42bb8d8283cb18cc32181e51da106fe2288ece8337190c75a415b809e36e48a340f58c26037c1e282312b360f243348acb047a21fc445807700f24a9c96888e90bc6025c05a80db936e016c21a40b5899a107c6f680ef0fad016e06f805a80c7015401f405b833e066c185403f8bc6025c016807f2c8e1dfc3c192290ac2353418282f2803b00742878217016a2a7c111806300b62d5424780e10a56147c5a98b510eb2151c0d0888b007e29b42668ad9166e2d3c0ba827b070a0f045868b43056213d41e59350807f00745a980b5153e016c5aa821700c6123c28f8b5103421d6428780e1016e0e0406d803f2469007607a8b59003a2d4c031805b16aa085c082c43107590076230801d2b5103d65a980b5153e018c10b805b16aa145c093843108c2007422c40b58a5a085c02d8b5500c62d4c1d6843129d1018e02d8b55042e018c2488b5280c72d4c5a6808500b629b456c8063166e3134149830680c70c741af8a5a80b72d4c05a8326803b00742528b54803b2d4c05b821709362d3400e872523fe29b44428062803b126c5a6821701c2035c54f80b70912036c1688b530eb218cc22984570196035419784b1003a049c1c0839500b6193421391bf00660bc202dc5c10c8608841cf8ccc803b2d4c28b851316b22d44549805b097e083c00e8bbd13b1036e5a987590c660cbc10b8b0d05264bac5e38613019a145c28987950f322d641548b51254e22eca19898f0eba4b4205ac217091a1244202407b875e1b7c07a4063842e1244a998084807f2d543ac8217092229b4528854915b2222c05a8b4d01c201ec5a18063007e0e5c0e082b1099a0b2459b83cb00b902d605a807b22562d0a05aca6d042e01dc5aa849102b2056c4b5896f01b61d9c41683fb0936000a03dc3c1033e2d543ac8217092229b413d8b4e80c71bac5a98b550eb2085c2488a6d14a201ec58683c501be0aa40318b510a2606846d180fd09de21fa03dc6df16a6085c5aa8491010a363443f888115b221343d8806316a201ec5d280b7075e03d203dc6df0a560e5c9ae8718807f085c5ac851716aa4b1c44087b110fe213401f8ba500c62d4201fc21716b2145c5aa92c7110222c443f884d09221d3c528806316a21b3c95a9289007d018e10b851f27561c846888b4c807f2d545ac85fb042e02e40df80b70562145c963887f10da222c0ac815b14a22d4401f93b5086201ec25881050596133412d825907962cdc03180b528b101ee10b92c7110a47fc43f884d12d644ac5a6845b08ee2e9c03d819481bb145c963888111621ec443f880f111612443a783c12a0a399c0cf81d70da228ec05c87010cda1dc41c280dd083d10165aa837f1699037606e800682ef05dc2a343ff980607e21bdc03d06f5076e2b281da829f15940a7418b8042062a085c10b0549099e2c3826687e707342a641db8ae6076a0a7c56b029d0c9e252801681630f14193832901610fc69f38794847b1244a88823c87db2f141b343ab8a560eaa192c44506490f262489566874b2df44c3898b155226d45a340659fde01947d24221999a4f54837864320d903ce0798220858f4bdc1ba8c3f19650a961e482a507da0e9416343ed874a2b3c5d482a487934d8415243a5958e0fb41e483a5159e0ed457343ed959e0f461d98a8887932b3c1d38ad6874b149417a8085127224f452b861915c10dfe250837e87432b5c5738a8906822b821cfcdb9058220b4a5f90e085e3190c8e8906d05e22f021cad3d5084e333211ac23508562e0a1c3d42114ed0e161e280df08190dfe1c3865e80cb0194036435d92ea0d72095c12b24d1045e29d9120815b2b1408b405d80ba02b2067cac5019d0496562812486ef2b1421c4349958a0d2200ec05d0039076e02e81da86e72b14ad34367958a2d5a080cac50201053e02e814e86bb01742c741e380ba078a04ec05d01390d6e02e879a86870174561433d80ba24420dac05d03690b5e56282d6866f2b1456d416780ba059a197cac51591086602e8218864b0174283431b80ba179a18ccac519610c5e5628c1c861f2b1461c42fd958a25f217dcac513a103b602e80ec85f3017435a42ef958a27f2057cac5015d0b9e562877c85a72b1458242a5958a27d214dc05d14650a5e02e84f880c7017403140b580ba02d2052cac501490a4e5628a2084e72b1450e426b958a5602134c05d1c7903fe56280fe84c32b1447f425d958a23ea11dcac50475093656289dc848f2b145054239958a286a10bcac5141908365628a0884132b1450841f9958a28520facac513ad00a602e8028838b01742bd4197958a27fa0bdcac5141d044e5628a1681e32b144f140c9958a27a2062cac5147d02a65628a4081272b14509405d958a031202cc5230635012e1e080a880573b5c02e8e7b1dc60ff441888a70056012c00882391d6d00ae02e8e7b1dc60ff4416883500720fac025801100b2135426984c700263b9476e866b00563ab455285c3166500ae0648ee306964f5474b804b0022160c1f5805d1cf600ac5fb82a704ce)) (q (ReplayFast.packedGroup 6 0x21e00b862106ce131452682f5124a2c22040c01b036e2ae40a7945b02d6057c15e8149028e0c9407f806107b209ec166404789ae0a94af5834b0216132c26a84231a1a10a404384630356011c6af8459013e0c542258080813f118c0ee8157085e01d400b8349176e027c1f687b31499027e00b8bb704422bac53b4081852e113c2e8941b0b7d01f658d823905ea2df2022c481100e278404082c300fa01ac483842108aa011404f812b01d1027e03584550e36241c210809f01524f5410d81028153005c3248455084201ac30280a9115622a408c8835115e00ac6518103021a589c2658ee8813f005c324871b120e027c455883507f23a6417881190151027e302809f1b7a12cc821409fa07e1be4838404580d6000c02280d920ca3a6c833906100660854a85408180d6020400184d501b2419474d90672012027c830408189aa01f4035890708420204088812ba7aa3bb417591a8822301f40358907084203a68278e9f12324162040c07d05920204035890727aa1084035810301d2043677782eb2355040e77582eb234d03a627d86f7115a22a43e688af17ca240c1ea8ec08103005c324806b120e020474c81190225020632483f91062229c931901109f6402a03ec06b001a13542318081058601f4748902720324084800809f8dee2402040c01708421354036800d00d61c6c0c880af08ca01fc7489019203600cca8592c300ae154c9de407d80fa10ca03fc07d049e135c219407d89961354006858727aa447488d86f70cd61a5466488c6801b448429d807d1d760d8c03e8ebb001a077479991210072356c881908d085a451c040948480fb045c006807d0b2e03a4a66809f220501f608190f300fa003408b807f22960e2488184cb227e05140ad80e9105a0a2409a8361063a2232081c117013e440c61580e980fe4234006811703ba3ccc8a3912112660504a90409f80fa01fc006808189ae0e2203ec07f228e448408b8db9105e1db4a479129001a07747998a7f083601f203fc4210b820444894400d801a01fc086914680ff05b4499812b22420fac0068fa71d7600bc99f882d106e481c3e694d7204a01fc8798c2b211a090402a94851bda52540a09461063a037c799818901020b0428c8767013e431203fc933025644847d3933f106e1f3475d807f2296535c8128d6301d20dec79982c5222101fe3448933025644847d3933f106e1e24416920702da0fac006834b1d7600bc6b182f3204a040c846824100aa52140f58ded292a050403f8753063a1a9406f8f330306062404086c105821d9c46890c5013e0802081c00d05e64094499812b22423e9c99f816d1d7630ac2b890f31e6601f4122813d020609dc1364103905a20e40b6912107d63e9c0958ebb005e01dc3b3841b020505b6890853b001a05b4144852481d30dec074416d926604ac8908ebb2a424232040c13f027a44fc94390f2801b045c7d3812b1d76440c0c6802f224205b441b878929f201fc0409129001a1fec8a5806b228e106c03e82c5222210f4136c4d3228504ae216800f04da05b48128fa7106e1f3409542f3a7aa4482136d1211f4e10b48a38933052a0a2c881908d0852108c036912904da1f5c41a816c84db168c01e892f080220b441788390eda103c9e692ed091e0d44690416da2423e9c01e9253229601ac8a38933080104468a38057224200cc03a806b229616341fb8d9b080220dc3e6810d2206117c272902503ba17aa086d12102da14ea081c099226244a48908095126636e4a49948b105e1db42289143020605d426f8277227e132c7d34103a25216844998103021a04446b18a810c22172a0a0c5a302060434088802d00aa09046b1893322420fac4c988db1bce0fdc3a9882d240e37b4136817325ea22d445d880504024e2c0a094d085e340ec82886f9209d09fe11c81f901e228ec123427b83ba0b2210bc39b048d083e81290170df2409a0f3c4552179079683e89c3212d005e9b0837f0d5a109c19b801683ab105c2df41bf84fe46a20cdc6fd07c5026e8e1911f237e429c7e890d70dfa14fa047c29518bd010e018804321ee459c81891690852000c1de82530f8e1f14453876d108a529a021c031008645a487b808f2192003c145829921260b8c8b3408f80060b0487b91690c923cec08a800f278e044a021c42900633b1c7698031008617ca018c03103ba17ca021c08f057e00ac2fa8589013620c4453803103363ad40f280428337023c2c4809b1062229c73c8031037e3b5491185df0bba156c37c8ea3105a481c01c80430d1e1d4c0f385c103363b2419a892e837f01ac0f340438966498476784d91da900c62fa8043011e075401885f502863b1c2c48e7907fa072441b883108123ad43c988a7013238540f28ecb1d9a12cc0df403187ce083c76a806b0061083e2fa820f0056010c15f808e841f050c76383691cf2010e2fa8ec70286010c0f3806b041d010e2fa81431d8e010c107ced524a620cc41888af114e23ac162802a808717d476383dd041e0b147678eb500560794021420f9d8e115410784571d99083e0358ed10c82288c76541e787ce00c67688eb5054600c20cdc3fd1062229c75a819b03ab0afc015419ba4c2192420e8ecc811f3b1c73c8eab0b12023c6c187e3106a026a047c08f1daa01ac7688e791d563b1c0ea819b03cd) (q (ReplayFast.packedGroup 6 0x21404d83190286029c02f83f3039a28b43ff407d802e096c023818b024a23cc01482750151005600b802f009e027406b80cb00a2027c12d82c100920b140ee80b705260f7c1f082030e560e4c03e80a301120052051c0170526005404dc9a304261a6c37a817c80fb005c14983df04060f843958393021602dc22a85f9002a268c04482790389005600b83192af60052017c01700ca013c04e80d70196014404f825b0582012416281dd05320a34092804701120c640a18031005e109c0019173212a432c96185e3105a558c9148495192e11548b64065809e0274028809f05820b140ee801300ca0a64146802b00fa46248ae8a8d213d01f616281dd0026027c1608051013a013c032829900560a3403e800322ae2a3484d407d83ba0a64015828d08a6115c5cc841d127601f414290cd212e4604905917e80fb004c015802f12ce06340358afd2ac501960ee801300220194145802b005e01f4321857f157a259c00190cd24c622ac3c394f9083645fa03ed1970836119a032c01105460194214919680cb190c03290cd23be41f2032c6430bc60b8c4b49096809f014404f82c100920b146b38289052a01940158011009e2af486682e3212d019600b809f052a0a240248d67013a035c028825b05820b140ee8125008e0d64032807d16ea2edc00b8b7514ee044c59e8aa9162e0f0c0b981c1039a4ba203ec01700a2027c144825b0092035c0928359058a0b04023834b013a021403e80af089a0bec2088883110e233461e92090d8a1bbc31e81cf04160f0c584406580ca114c22b84690146026c3218fdb1f063e549058fd681473f747c28fd924163e5a04dc0a301363e041718f8e8147288c4b485e31f21019600180651f263a244e18fe2813b005c06b8051013e096c1608049058a077404e82890146049402382e7002e122408582950512359c21782190046104c0548349014e19243258491241e3bc487186e12165029e00b8baa8147028c009409d80a2027c12d82c1058a005c244804903ba0b9c7aa829302160f7c61882190406081410384550506027426084da8147359c14482950022478c015804f03ca00bc08c857f0a19013e0278c6f213d01f600b807c80c30bdc11c4051801a027c12d82c100920b140ee80cb01ae018422b845500da131c26980a7002642e488291071732442c889824307d600f496180a3030204fc028882d05320a342be8766814f005c03680a70b82359c17380cf017e30c41c682ef15962682053c0a7017f005c03682e708fe03ec0148bab015306d405440a7802e01b40068641223e430c897858907f220b44189229114e547418b4061801a0b0416281dd00c2004c85c9105221a178c01e92c325ca558c4168191245a01ac6698453220e24fc926910a80c3035c00682c1058a0774030845300da029c26d8191010202fc0a98685252654bca0f40a7801a01ac06c911d218245047d1803d03e5018600680c9014e018406cc6fd0b760202064c00d09b6064404080bf02a61a14079941e817f00342dd85d2815f005c1a440a986221b9c0e2409f813e0a940d682c1058a02a40d8801703ba2adc2b38a31054a02dc2588cb306ea02bc0528237035102be22a84571ab61d12054c09f002e0a9416082c5156e12c42b382c6813f06b4054800d0582077404f80910df2020204fc1ad013e02a400682c1058a02fc05790c72246162401e8aa5258620b44189229245a229c06b845708aa01b489993830916123ca8e80c8815f005c16282c1035a027c05480bf001a1be406c90bb0bc6115c22a922300da445c4518569015d036600681ad013e02a437c82c5058202fc60f85e30bc2079a05fc00d017e156c2f190bb218e430401e832a817f077426d8191001a02fc63a9122817f00342c38c1f223a073430388ad103605741d140a9858a02a451880108153003416282c12172178c0ee8013001e00ac0179105030201b422b800d0322558a04fc2c50582027c05b8365071e035c052409f802e06b416282c1001a02dc57381910cde035c04f8f551966115c1bb409f813e0e3c052c01705a60e8204fca99067d021e87f90f50286439c87b813d05b102067cf8f890b122b72030d11d218208448968fa3007a253c9614041802e0102023c375051232ca022d1a70afe11946028895113e20e43e69221081e095485283632095006e15281dd008e006c11d80611911006e023820703ba006c0b58147194e057c15284d709aa1164085823b00c22a8c5d18407008a01d421695eb010e112c2fb80850102010c9be899727aa2dfa040c0170102048c90886208103005c35e82e715e5011e040801b02d605240af8147014a02fc0ee8ca7054a135c26a8459088e11f40228075085a57ac0438d0d067a0d7c6468046810f005c15281ef125a0c64143804326fa55ec23a4045808a10ba040c01b02be05ac0a4814709360292030c08703ba135426584d70102042c10383d90592542404f84072aba1164214842700c1027e152842308422602043c01b02d61354265808108c633ec04f80e507b2021a04fc47b06e50186040806101ae0ecc043c9050599018600d816b02be357c0a48147010e350448280ff059a0f640304087802e006c0b581470292057c15283590696055c0ee8981054210bc12f849b014a087c043822116ea021453b945d16d1) (ReplayFast.packedGroup 6 0xab4374809120b100e6009801b085a10a400f921118a9007e009842908c6003c0458001084610b4145801f0072006c19c8f3080730a2c01c8f3f1ea23c8401d80c8807300e4048803d23be135477f4039a3be3c8a00fc039003e01246f386e9012242ba024c03904b61174024800d22022a9497290c30bb602cc14d80c88093045404d401f8036007c8bd8649022a09ac8e690b300770c7455f8465019d007e00d8039001a01a4893908b258620b441c9207081e24bc247831d04d5006e3258048802710a422e8463001e022c0008423085a000c01b803900da004c145825b003655ec00f8df70c86264c2698856803f47648e490b107fa20b4903892f04ca0c7416880e88037006c8ec9171154a4b9406490db0bb602cc14d401b9bee1a9a009c00327aa484408d9062802300540094001801e10a414a800100064f540094001852a0a3c2118429085a01ac000800d1366023c3208c05199e227c44c85e30f9a229c00f86050252135c03f820f05864002000c42d0852108c0358295051e022c90880010022035c00d9437019d004600882c30076413c7fc904d05c6401201dc03b011a403c3698ffe811b024401e8f6505c63d8a01dc4f320e62a948064011a51a00ec04684f320e6004420092e510621784453905d09661154836408d807602347ff87571ef10236060808d08aa024401e8f6f244e3dc2060c0c10e6205e2060c6fd11c5023612487411ee900ee946904f1ff24114826903b199e4f342f08899208e229c22a84b32095000694693d5011a0004161803b025a1b5201dd1c30022066c29991bf08aa46ba000ce3f025a04343558895000251d401d92072a7a3e02046c0d709ae57ac04682c314ca006a046d3d5251a094c3e387c5114e1db408691c523864984008406b852a0a3c231845d00d61354946834b055a02349ea8255241e1f2c3e387c50f221fd4453876d021a470c7a48605022a126417f95a10181043609685ca811b0ab4946834b2a0e0b2c167846b054e02cc1cb84d3011a20dc44f84011ff24f34826408d855a1dec3fb808d209a3ff4671905720ea41cc78c8f7704ca099c16884e72055023604690591ff606cc822408d8dd23c4c8278ff9022a023403882ff04560312035c295051e00344d9808f180a227c3e684d5055a007e94682550375004e0018423003e414c009806b20c601b4a8386e8803f00cc74d801309ae16da009c10d085a007c009410d821a132c82f410da0ce19ac26a906120ca1bdc086842d20c5043600190670b820aaa009c00320ce41940098111007a04349298831114e4f5420a8dbd20c2416c22a8037025e2aea088c10d0b06004c99f882f0eda20cc457811323ba04446ad91728227004c01e810d012304bc97240139fc602440898015006e00e41fe8aa510623e4c45382bf24c2004a089cf732a620432088d2bf0d7a1552086c42d1fc200f48ed858d24a620dc3e6810d04aa418a086c42d23b63f849298831114e47642c6926124c606e415f90da821711b411c8b79135a2d92080ca7503ea124404440cd82020202025c7b5033e0744025405389221d646d18885116e47fc43f880f254e222c0d0851304620f1430980df070a0b8496880cd01fa4bd49bb80530b46025c05d857f016a00fa081c48914f10186030846c802f005c11a4101802e0e9207fc017070d03de00b80f681f7005c57140f3802e0402076c0170c4103a600b831881cb005c1ff40d9802e0c3a067c01705cd032e00b82e48193005cabf40c5802e093205fc017155102a600b8b3c8147005c5a3409f802e2c5a04ec01716c1026e00b81128113005c53b4087802e2da2040c01716e901c600b80c480cb005c4c34051802e262a027c01716dd0126320800c808f00841da8397002e0b4c49b402f802a0b22010c017002a00841b28a9909623062010c52b12ea542434b8699002a0b245d192cb0f2e2c841b082070db6539442082ec802b00541628049004214aca14871a8043013c00682c5002a0b0402481dd04b60084023818b14aa5424295869712120a2413885b500a1008600a82c52a12008403582c500920054027852b2a121a5c065802900ca47b412d800d058207740178d0502a20c4c028402f802e14ac8f689752a121a5c14481d5005e0be4229844705ce01b2032c25b17461d846b382890686105c1ae4021858a0b0400a81dd0a5625d4a848049004229540328ba325961d841ac8203040a0874264815480cb005c00a82c500920b040108a55026e1bac027800d03ba0204032852b077202dc5c1898900e244740e68a9701e2037c11e407d802e0c5a038c03d2ac6178c16c90c080cb42e488285e318e9014696d8086809f005402795a9002a0b1429589750582032ca84804f00a20ba402480650a5647b44ba950900d616fc2b586970b2e13240768417089e1b7418d4065aa12165c134879700bf005c1494051809250a434b859705160a34ad4842f00e216f40e29635088e1062027c017002a0b14295897500925424a1486970b2e0b04229802f009e0a2413a96210525013ea8485970d2e14ac4ba802f23da50a42e885bf0a5611a2017c2690bf2071200ac0170582012416281dd013e096c02880cb01ae02740278065005e01f4149801507be0f84229845704061cac285839300be200c151405f802e0a4c5d783df043e)))) (q (q (ReplayFast.packedGroup 6 0x34153816525a20cc404a87e90fda4a9c3f585e1100a2144459840b066602ac27b8675095900660fc803116be0384040861100062b840038a7506b22cec0b983c3010a1a943a98229003100c624d802f016e2b8400080030102006c0fc806d077608fc057402f95c2000c040801b005e2d7c24d806d006e02bc00a941505224842017c00315c2001c53a8359167605cc1e180850d4a02043a981f904521844070802f168a006600c8aa71572069c5b6402f83f2001c53a82290102006c97b83a7162a02bc00983f1023d00660fc80e1010218440018ae1000e29d41ac8b3b02e60f0c04286a50ea608a40cf80230a6a2de43648796800f020400d81f9003a03943ad806d000e17640708032800f020400d80e500da07e400e83d7104e21443ad897f1306126c5af95410bda266c4e78057005a026400380192c8e05d40ca401982de29d2003c1f9130625fc0408ae1003a0394017801900362c54036849b16be1d6c4cd800707ae209c42889cf013200b42f6805701c202dc11783bf000608040188aa70ede0f340d18b4480632b8400c8b1503f2020400e83d7103e203c00181bd08824fa43758b45079613d2003c3d7104e21444e785e1005a55042f685a100ae15fc070881f101e001c5d889e7007e05bc1128440803300bc0fc8081003a0f5c41288b7103e203c95388270f3208bc1df80e5003625fc4c1861301be21f49228a0711d248cc01680970bc615fc2d18055007e00c420f817301de0062018c8e900aa025c01680da805f039400640038102006c0fc800100062c540578613005e007411783d70dca207c2e092a7007223a2017c08100062c5430983c5015e00bc0a1801b12fe02145d1806d001a2de4213841b0bf6137488090f907d243da001c1f901022b840188ba316f24bdc5a2874d0da2233c59d800100362d9c01d8003002a097c410803d0d5d00ee644899680632b84072800d0102006c03681f9003a0f5c4118805000200c420d8427191243e487b82a300ba015c2c4808504be2ceca2383f6805f020400d81f902ae29d41148ae100760214020801d01ca1a340368c8903fa07ec02e802e8083020404287530076000401881f914ea2b8411481570036233c59d83c30d4a05cc93b92f717462a9c5a28baf16f21b44025818f041601b401ec49b071500ee04080850ea607e453a822902ae00f401d94fd16cd00f604081f9162a184c0578a750452055c47487e90f564d545b3403b8b82000401cd40b15c100ce24d8b5e8047088c1c1401b810a006c24480cf062a024c0fc80230066144c01c40338912008cad484310a561bac00d82090d46033c18a809303f21d4c01986410c9200ec441887f119a21b45c893c10d12091ca8483ab072e4c2c00e403b833200e61dc807c80671a8c0678465238200040808ef702ea08b4019854507f6220c416883310ce233441c88af28ca0614a458d7f1721008e00d82090d4612240678315012607e411c80ad0d9e00ec01c803d0c16184c0118197170a120c20184310892138c257804100fa23bc15d4041837a14b40b388f71fd500f624480cf062a02b411c809303f200f42968e5b093a08b4080403d84721b3c0fc807d05fa089c24e8961078a00f41774039803612240678315012608e436780ad04121a8c0fc87530c9218dc01c86f914f24c2c03e801d26a60f6c12381cf007b4bdc0cb403b803612240678315012608e436780ad04121a8c0fc8753007600f432486370df24c2c53c801d00fa089c9a9849d048e0e9c6d7403d8912033c18a801b015a08e410486a3012607e48e08df9000214b426a810105f63bb47e9849d031a18ec16b403b8072470426991c680731d4c3208637172212ec46881f71239006e24480cf062a006a017c89d03862cea00dc01b05ee08bc1df83cf09222d9c5b68753091229e403e81a114ea2a2c1fa817512e6209c0848200803712445b6802f09222d9c35180cf0ea629d41148175020601f40d0801b0d7e23444698869070a51941d88b14805f122453c8689003a12445b38b6d00fa088c0d0801f16f2040435180cf09221d4c0ba8ae1003600bc4678b85113a100c2ff402f89222c5405783c5070a10fc006401f876a5422009c02f05990046114820b0a6a1e64090400f8c26037c17a83c5016204ca004c61305ea145c9bb40038f0a02f2000c423085210b4007801500024f540088003001248443209022801310b42148423001e005400093d50022000c9468013003e41b422a85750012417200fd3d5002a25a41fc85530bc620c480688a7058612cc0bc4013885a10a4211800f002a000400189690aa61a02001d3d5022e41cc82c92110b421a02000c42d0852000c01d8001085210b403a80430006003c06b84230026200c0208ba3019e111407691bf008a4702009c4550086010419680ce801f003c0458001084610a421680750026007c02180390516096c01d80c9019e35540ed829a8077483c01d4039800210a42168075003e010c0098463084600e4908803b8036447a01cc0390076413c8228f13180a227c3fb803d203100ee946803b0f8a1db46d281bf1e8900ee12a84d5055900e6946904d1e92095c3e387f5007a447a00fc0130852118c0008423085a4f5400f803900764df48398f1907fa20dc3fb9023007b045403880c506a60bfa01dd3d509aa) (ReplayFast.packedGroup 6 0x3401b801b000633b424b834b072e1bf4003801316820ac41a68bba8083000c00e801705ee021400d808314ad00de0018017008e00748f083970086010401b8aaa808f4bdc020804314ae005c5738ad7127224f40018231008e055c37180a5151202ec0e4815901b9011e00b8003258e22043d88231202a0f44544801301ae14b455c89048083010c0018017258e222c41480411746007454c83d68083010c02380410006005c963888b10520d2c1eb801d25ee0ed4098801325960ad4102950900930be421b85848087010400b801b0006233c00e82f715da0d2c00340418082010c5a0804917460d84025c3b52596081c3cb95090db21a644ec40498082000c00b92c7111620a40218b4107722a6c00e82f723c235d41cb80371669010e0018017258e01044b1888b1052220445887b110fe0b441188759003629a404283f5003a4bdc59a86d10dfe031c54d804503ae541451d86a10d3e2bda020c003002e006c020801d05ee196c57640418082010c57383611745010e020817f1512010497b8003002e0b4400d8ad7258e220445887b110fe203c11887590da2075ca8290151476399c1ce928925ae02ec09e8d8306061f8c3f087a5115e0584349803f807e5672020c003002e4b1c44088b10f62220c402887f0462010c0208085002e006c00186a52b3a245c02492770696513c5384049802e006c97b8c1504ea0b440018bb5008a21ac1da87611746034c1448291056a0be45ad4045901e1d640eb86d11cce541425b839d14761bfc96b866d027501060218003002e4b1c43f80850786005c00d80030d4a5674020404384be0f0c0018017258e21fc168801b010a1a9401f8041a82a4bdc00180170eb229ac5378611096e07fc53d86d7076a1c4caf38a72807f1a941e192c7110222c444188cd100a1eac43f875906a24e2c9fd9345093e5654336813d00f21714a4a87d70faa1e9445787fd02c61a5418481692a0900f67339015027a075c01a80dc8067004c01982ce80770d2c00b80f105ee006c042834f1512001c54d402d81be08cc3098b2b07921e34334823d10fe00b42bf92a7131a4b42007d3bf10fe4a9c443888b0c262e349258759178e03f496888e9005a2f541b78371070a073c00781870d720d5c4058dec805700ac030400b8eb2184c50386690b8a1ae40e785df0c0e228c914920700760abc00580e319ae0b8201dc2df05ba039c13740398c2603f456588e111d100de15880128063170c30794a8805700bc1cc8246802f000c0428755002e033c244809b04620c5453c804f017e021c0d0891f1106222c4338089013605d4a328385080650dc04f40178006005c00e802b076a00dc236402b8056005c00e80030136021407d801301120a9ca99887f0062097c01c80bf24ee0ee41a5846d0b02021a01cd2a700da026c1188039013e4bdc4679415014602a404e83c1033e05cc21240398c1a126c04e4031aa6621fc953809b2b3a02a4467809f01be0b6a015c017003a000c015846d006e00c4042403780ca01441d383b30146594c05f40318006005c00e802b011254cc44291ff00720334018803701fd00c60018017003a00ac236803101f6022404d8039019a02fca9988810f62014403a810f00f201dc0e381d924de013c0c68159033a58ec1288301101202a41ac902f002a2e5a01cc003002e0074015846d01f60224a998883100a222c3a7809b0462019402881bd24ee0d2c1ac80a901fe0f0c0b98333020e01e403b805901d6103409e804f034a2fe2018c08501120e5c009802b002e0074001809b046254cc441888b0f56201401c8075020e03ec01d80bf014e00c497b82b907be0f8452d8203040a1cb439580a9072234141a38025061a077c1ad8b28807749dc1a58359015205cc19984cd06020dac1d480a28073000ca99888523fe21fc43688830f560e5c015846d002e00740328051013603fc01b80a7037a49dc11b834b2b5e064c0fe817102de055c08e80b7006a07c40f4850f035e030c07b40378026026c97b809f054a037c1ac811d07c202dc39682cf1a0a0094019c259049500ae00b801d0006026c1188ba307720d2c0428089017e1d54a998883110a222c3d591ff005600c49ee819303fa072408e40318136041c07d835901520cec0e084cc80570ee405f8017003a021404d80030056043c0e38067009d00ae00b801d010a0ed45d1802b014203fa00bc017011100be1d7802e802f02141e780030106539c1cb8017005f03cc009402381c21d64093939b095100662938460802303c405f89cf1541001600e80031656021400d80cf00fa06649d7804e8007000c0028a8a800f0174138829f00d90016003800516be000c040801b15c20c7c46780af060d001e0fc822914e900160fc80e1010218441e780030696006c0028b4507822b8493b8aa71746067c5bc8baf0e9a1b440038b3b119e02bc00685fd0032004453a401986961a7422188b30ca61ae42cf835500de1732003c6d1033e0f04003832906460804ae040078da20f041408023102e0c84733400595c24bdc1d3800306960f841ef8013063e1cb48f3820505720d1c1a28d05004a077c002814b139a096c02640038102006c4bf898303f2000c570800706b229d40428b3b04521d4c35283c302e600bc0188b5f0c22038400c8b4525ee0e9c58a80af0026)) (q (ReplayFast.packedGroup 6 0x5c3ac801b003a002411c80670126144c0d08da3246a220c43f8881110a201446687b1116e2e940058031001e065c1e286130ca214941e381f5041a1a949c5849f06da07fa007c01d000a002411c804b076a004c15a92cb040a2e8c97b802106c204c4024801e801700142928005003a002411c804b000a002411c81f50006005c3ac801b000e03c403380931b46222c0d08085044e065c15283c7041a567416a84cc801302140018005000e03c4130801700360d0412392f7074e065c2928013054e0adc0fa8009004e08341ac802507c1002600b8005000e03c400d80031c3221fc953806d0c1a126c0bd4007800e021400280170036000c0fa8009003a539c1cb83b9002608e415882168013031c003c085000a005c0018197078a184c0fa822d0a4a001c11b9277076632341ac80590472083404986a50939001e00b801b0006007402f8082800b0024002800700be000c00b852b0772004400780090a56001400b801b0006002c5878b13152e126c6a08513002a56ea005c0170036001c00e800500be000c00480850dd6006401685130015006600b801b000e001402f800f060e2d72007c0090a560014003805f0006005c0078011935a02dc0828460801f0024a1980170036001c00e800500be000c042808314dd002e11892c700624784576887f110a221c1cc834f254e22dc0054009800a001c02f801d0006005c00d80092c3e2c6c4cc899500a600445b9851f001e008c5b24011802e000c003801d0012587c2898b730a1e001458d82a9037a1d6400d800f16ca51a4218872108c223cc1bc400f89360c52004c009000a001c02f801d002e006c1db80028013001c5bb800f072e0022007c007003a000c24b8016801300140038c91000a001c02f80030462005c00d800f000e00740048a9517750026002800700be007400180170036002454a94868013035c06880192a5e10c41538331173d001e004801705ea001c001801b00220ed44cc899501ea29ea008c009002e000c00982a725a2186c3f64009800e001400b801b00062c6c1da808514c654cc5638883078e23345848011093e143c2764007800a001c15280030462005c00d800d0bfa17ec01483c50c26037c01980370a2e38640048bc701fa21fc44580bb01724a9c407893d1272016c96888e9016a168c031403380521bac0194037800e2a22019c0170036000c1d98ab9010a004c15392d10fda221c9639533290d00a60028ac7000f001c042400180020a8a003c005000608c400b801b006e49dc01d953314b621fc440880f0f62001c17a895512b22c2454b851700522c2c1ce803c800f005c00d8003007654cc44088b10f6221fc953803714b649dc0028231000e145c01c8959161200fc0228b0b00530e9c00983e1056e00963968d05004a00a406a8032807f00143518b10807700dc93b86eb000a005c0018a6301b20a74963887f254e00e201bc6eb000a005c0018359006e0364534800d0d4a00ec43f92c7053a2ae4a43403b802e00145318613078a244c48b800304621d6400d84b703fe29ac37883a702ed00de00b801b000654cc44288b710fe4a9c1a58759006e143c2968011000e0f1430982f5178e4b4497a84dd00da00c412185e30bfa078422880f507de445a01bc34b000a00dc00382370766382c41f4037802e006c0019533110a22dc43f92a70eb2145c00892d104860f1430982f501ea4bd426885e309ba00c42a885c1001a005c0018bc703c23332008c005002e006c001803f1611001e00280170036000c4938923152e0bd407a40058006005c3ac801b006e143c002800700220ed401d834b0086145c02388cf15360a740b980eb02ae0102023c037000a010c001851707a20042021c00500220ed457380370a1e00140038011076a2ab497b8b4b033e0f0401d834b000608c400b87590036233c5a08085053a05cca99959d287a03ac43f825f0396107ca0a8107021500ee0028011076a005c00d80030076010c4678b41010a296c53d4043800a00441da8ae70077001400880370006145c1e880370a1e001400380030a2e00441da80170036233c54d808514b60a72008c037000a143c00392f7002e006c0018013054e00445d187a9053a021412f959d146a233c5a08517176900461a5800500260a9c01b850f000e4bdc00b801b0006010c397873712ea18b431780cb07ca0a741018085007654cc51a8883119e233400885c1187a1b12008c0170036000c00280370a1e001c042953311061eac00982a725ee28d415982b50462004402382cf24220a8422980750a164ee46434047802a096c14b84608023005c00d80032a6621fc4268005002600dc28780070462074c03a82a1002a198c00889048087001400982b5054e00dc287803b0086012c38d871306c209f417c4043806e143c002800725ee005c00d8a35119e010600b801b0006021414e9533110623341a5850f187a482434484db0956218c0f6851716d500ee1a5800500260a9c01b850f000e4bdc00180170eb2006c0ab84d70e360a743548a3501d6233c0b98b38800f34bc93b83b30e5e03e45179412800b010c1dc8007002a2c7c00240078082010c1dc807b000b001c41388870009001e02080430772005c00e82f700360f5c1a5800700e635d401d401188c210c422280108087005c00e82f70082) (q (ReplayFast.packedGroup 4 0x6007800d000a005c00d8003047200041a5800701e238640a6888310fe221400e88cd116e02140088197078a13442928359041a1a940b492088003001400b800f001a08e400d806d0006021400380f10022089c28b8e19032e21fc30992a724961704292849b000247940bd401185a2005c00282390bfa003c00482610036000c07882270a2e38640a6803110fe220400e880f0f6222c497b824704fe399c022867115ed003e002800f04e6003c1a58ba30021003e00480050006005c3ac801b001e001c0788011076a019c04280138026024c0fa82a70a26368c441887f0f56203c4368529048e1b5c9d0837d0e3e072419d86a904c50046002800701e2002405b8261002e000c11c801125ee0e9c0cb82a500260b3c12d8259010a07d415b8027041a0d640f182128023001411c80170036000c0788e1910fe203c28b800904c209743ac824704fe067c1ce8d450bc626e42fe8639096e00d4733867129c604f43c58135279e1582007c005002e006c001801d001e08e409c800701e1003e00e8005002e006c00183b9005e03c4123839927c90026008800f00120f3c0018005000e03c4113801700362cac44588292b4200ac1e9401180120f3c0028272801f00140018009002e006c042800b810607d2004c085000a001c07882610006) (ReplayFast.packedGroup 1 0xc002800f002e006c042800100160072000c00500020ee407880090006005c3ac801b17460ed4033834b0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35364 : (runProg 6 (evenMask 217) (s35364,get4 s35364 0) p35364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s35364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R Z7188 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4800,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5991 u98 98),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2775 u22 22),(R Z6566 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3759,(R Z7307 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z965,(R (R Z5047 u76 76) u112 112),Z965,Z965⟩,⟨Z2025,Z6120,Z2025,Z2025⟩,⟨(R u113 Z2953 113),(R Z6729 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R (R Z3996 u26 26) u90 90),(R Z7509 u88 88),Z353⟩,⟨Z1235,(R (R Z5307 u20 20) u112 112),Z1235,Z1235⟩,⟨Z2331,(R Z6256 u98 98),Z2331,Z2331⟩,⟨Z3200,(R Z6887 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7689 u98 98),(R (R Z562 u76 76) u107 107)⟩,⟨Z1479,Z5605,Z1479,Z1479⟩,⟨(R u49 Z2543 49),Z6438,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7058 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7211 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4836 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6023 u118 118),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3803,(R Z7353 u98 98),(R u1 Z212 1)⟩,⟨(R Z1019 u88 88),(R (R Z5107 u26 26) u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u100 Z2062 100),Z6156,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3023 63),Z6763,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z378,(R Z4110 u76 76),(R (R (R Z7529 u88 88) u98 98) u118 118),Z378⟩,⟨Z1344,Z5440,Z1344,Z1344⟩,⟨(R u106 Z2380 106),(R Z6310 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3234 63),Z6929,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4470,(R Z7730 u118 118),(R u15 Z622 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5853 u107 107) u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z6472,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3415,(R Z7088 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7245,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),Z6054,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z6643,Z2871,Z2871⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3845,(R Z7407 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1108 86),(R (R Z5188 u112 112) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2119 106),Z6190,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3094 u44 44),(R Z6808 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4208 u20 20),(R Z7561 u88 88),(R u1 Z423 1)⟩,⟨Z1388,(R (R Z5520 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2468,(R Z6356 u88 88),Z2468,Z2468⟩,⟨(R u127 Z3260 127),Z6985,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z677,Z4638,(R (R Z7764 u98 98) u118 118),Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5906,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6510,Z2647,Z2647⟩,⟨Z3467,(R Z7118 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z113,Z3704,Z7274,Z113⟩,⟨Z934,(R (R (R Z4935 u20 20) u76 76) u124 124),Z934,Z934⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z6094 u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6700,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7484 u118 118),(R u15 Z309 15)⟩,⟨Z1154,(R (R (R (R Z5231 u20 20) u26 26) u90 90) u112 112),Z1154,Z1154⟩,⟨Z2205,Z6220,Z2205,Z2205⟩,⟨(R u127 Z3162 127),Z6836,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4370 u26 26) u90 90),(R Z7643 u98 98),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5563 u26 26) u90 90),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2524 49),(R Z6390 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R Z7036 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z714,(R Z4751 u20 20),Z714,Z714⟩,⟨(R Z1654 u88 88),Z5967,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R Z6542 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,Z7155,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7195,(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R (R Z4813 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,Z5996,Z1785,Z1785⟩,⟨(R (R Z2779 u22 22) u38 38),Z6572,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z179,Z3763,(R Z7316 u88 88),Z179⟩,⟨Z998,(R (R (R Z5059 u20 20) u26 26) u90 90),Z998,Z998⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨Z2965,Z6741,Z2965,Z2965⟩⟩,⟨⟨Z360,Z4018,(R Z7515 u88 88),Z360⟩,⟨(R Z1260 u26 26),(R (R Z5418 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,Z6271,Z2344,Z2344⟩,⟨Z3213,Z6894,Z3213,Z3213⟩⟩,⟨⟨Z576,(R (R Z4410 u26 26) u90 90),(R (R Z7695 u98 98) u118 118),Z576⟩,⟨Z1483,(R Z5740 u107 107),Z1483,Z1483⟩,⟨(R u49 Z2547 49),Z6450,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7068 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7218,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R Z4853 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6028,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2847 127),Z6615,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,(R (R Z7360 u98 98) u118 118),(R u65 Z226 65)⟩,⟨Z1038,(R (R Z5112 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u102 Z2072 102),(R Z6163 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3031 63),(R Z6779 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z394,(R (R Z4136 u26 26) u90 90),(R (R Z7537 u88 88) u118 118),Z394⟩,⟨Z1351,(R Z5462 u124 124),Z1351,Z1351⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R Z6948 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4522,(R (R Z7739 u98 98) u118 118),(R u79 Z645 79)⟩,⟨Z1529,(R Z5863 u112 112),Z1529,Z1529⟩,⟨(R u49 Z2608 49),(R Z6488 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,(R Z7094 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R Z7250 u98 98),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1901 102),(R Z6064 u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2875,Z6651,Z2875,Z2875⟩⟩,⟨⟨(R u86 Z281 86),Z3854,(R Z7424 u98 98),(R u86 Z281 86)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z5209 u20 20),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6198,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3124,Z6820,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4236 u20 20),(R Z7565 u88 88),(R u65 Z437 65)⟩,⟨Z1393,(R (R (R Z5530 u26 26) u90 90) u124 124),Z1393,Z1393⟩,⟨(R Z2479 u44 44),(R (R Z6363 u88 88) u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3264,(R Z6998 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4694 u112 112),Z7779,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5926,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6526 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3493,Z7125,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,Z7280,(R u65 Z118 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1980,Z6099,Z1980,Z1980⟩,⟨(R u49 Z2914 49),Z6706,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3883,(R Z7490 u88 88),(R u15 Z318 15)⟩,⟨(R Z1177 u88 88),(R Z5236 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R Z6226 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z6842 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4376 u26 26) u90 90),(R (R Z7650 u98 98) u118 118),(R u106 Z503 106)⟩,⟨Z1452,(R (R (R Z5574 u26 26) u90 90) u107 107),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z6398 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7041,Z3318,Z3318⟩⟩,⟨⟨Z718,(R Z4764 u112 112),Z718,Z718⟩,⟨Z1659,Z5972,Z1659,Z1659⟩,⟨(R u49 Z2718 49),(R Z6547 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3539,Z7162,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7201,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4820 u26 26) u90 90) u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z6004,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3773,Z7332,Z194⟩,⟨Z1005,(R (R Z5067 u20 20) u107 107),Z1005,Z1005⟩,⟨Z2050,(R Z6132 u98 98),Z2050,Z2050⟩,⟨(R Z2987 u26 26),(R Z6750 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z366,Z4046,(R (R Z7520 u88 88) u118 118),Z366⟩,⟨Z1280,(R (R (R Z5425 u26 26) u90 90) u107 107),Z1280,Z1280⟩,⟨Z2351,Z6284,Z2351,Z2351⟩,⟨Z3222,Z6905,Z3222,Z3222⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4415 u26 26) u90 90) u124 124),Z7709,(R Z588 u44 44)⟩,⟨Z1496,Z5751,Z1496,Z1496⟩,⟨(R u49 Z2551 49),(R Z6456 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7074,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7228 u98 98),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z4879 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨Z2855,Z6620,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7380,(R u65 Z238 65)⟩,⟨(R u86 Z1051 86),(R Z5125 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2099,Z6174,Z2099,Z2099⟩,⟨(R u127 Z3057 127),(R Z6791 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4158,(R (R Z7544 u88 88) u118 118),(R Z403 u88 88)⟩,⟨Z1363,(R Z5506 u124 124),Z1363,Z1363⟩,⟨(R u102 Z2394 102),(R Z6342 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),(R Z6956 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4540 u112 112),(R (R Z7746 u98 98) u118 118),(R u79 Z656 79)⟩,⟨Z1536,(R Z5868 u124 124),Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R Z6494 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7108 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7256 u98 98),(R u1 Z89 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4919 u76 76) u124 124),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1952 102),Z6075,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2883,Z6664,Z2883,Z2883⟩⟩,⟨⟨(R u102 Z288 102),Z3863,Z7437,(R u102 Z288 102)⟩,⟨Z1129,(R Z5219 u20 20),Z1129,Z1129⟩,⟨(R u106 Z2172 106),Z6204,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3128 63),Z6826,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4248 u20 20) u124 124),(R (R Z7595 u98 98) u118 118),(R u65 Z449 65)⟩,⟨Z1404,(R (R Z5537 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u49 Z2512 49),(R Z6372 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),Z7006,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,(R Z4733 u76 76),Z7812,Z692⟩,⟨Z1617,Z5955,Z1617,Z1617⟩,⟨(R u100 Z2683 100),Z6532,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3500,(R Z7134 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7289,(R u65 Z130 65)⟩,⟨Z948,(R (R (R (R Z4973 u26 26) u76 76) u90 90) u107 107),Z948,Z948⟩,⟨Z1990,Z6107,Z1990,Z1990⟩,⟨(R u49 Z2927 49),(R Z6711 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3907 u20 20),(R Z7498 u88 88),(R u79 Z334 79)⟩,⟨Z1190,(R Z5260 u20 20),Z1190,Z1190⟩,⟨Z2303,Z6232,Z2303,Z2303⟩,⟨Z3185,Z6866,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4380 u26 26) u90 90),Z7670,(R u15 Z517 15)⟩,⟨Z1456,(R (R (R Z5579 u26 26) u90 90) u124 124),Z1456,Z1456⟩,⟨(R u113 Z2533 113),Z6404,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7045,Z3323,Z3323⟩⟩,⟨⟨Z722,(R Z4771 u20 20),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6556 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3545,Z7171,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R (R Z7205 u88 88) u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1817 u107 107),Z6018,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2824 63),Z6592,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3795,Z7344,(R u1 Z201 1)⟩,⟨Z1012,Z5101,Z1012,Z1012⟩,⟨(R (R Z2056 u36 36) u38 38),Z6143,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u106 Z3008 106),(R Z6754 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z372,(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7524 u88 88) u98 98),Z372⟩,⟨(R Z1286 u90 90),(R (R (R Z5429 u26 26) u90 90) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6296 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3227 u118 118),Z6914,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z618,(R (R Z4419 u26 26) u90 90),Z7717,Z618⟩,⟨Z1503,Z5829,Z1503,Z1503⟩,⟨(R (R Z2593 u98 98) u118 118),Z6464,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3397,Z7081,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7236 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4897,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1891,Z6044,Z1891,Z1891⟩,⟨Z2863,Z6631,Z2863,Z2863⟩⟩,⟨⟨Z249,Z3830,(R Z7400 u88 88),Z249⟩,⟨(R u86 Z1058 86),(R Z5182 u107 107),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2107 u42 42),Z6182,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3080,(R Z6799 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4197 u20 20) u26 26) u90 90),(R Z7549 u88 88),(R u1 Z408 1)⟩,⟨Z1371,(R (R (R Z5515 u26 26) u90 90) u107 107),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6348,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z6971,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4552,(R (R Z7752 u98 98) u118 118),(R u79 Z660 79)⟩,⟨(R u86 Z1546 86),Z5874,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),Z6500,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,Z7112,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R Z7263 u118 118),(R u1 Z100 1)⟩,⟨(R u86 Z902 86),(R (R Z4924 u20 20) u76 76),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6088,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨Z2902,Z6692,Z2902,Z2902⟩⟩,⟨⟨Z300,Z3873,(R (R Z7451 u98 98) u118 118),Z300⟩,⟨Z1148,(R (R (R Z5224 u20 20) u26 26) u90 90),Z1148,Z1148⟩,⟨(R u106 Z2181 106),Z6210,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3151 127),Z6831,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,(R (R Z4315 u26 26) u90 90),Z7639,Z460⟩,⟨Z1425,(R (R Z5541 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u49 Z2517 49),(R Z6379 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3272 63),(R Z7020 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,(R Z4738 u76 76),(R Z7830 u118 118),Z697⟩,⟨Z1644,Z5960,Z1644,Z1644⟩,⟨(R Z2695 u124 124),(R Z6538 u98 98),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3506,(R Z7143 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3745,(R Z7293 u88 88),Z152⟩,⟨Z952,(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),Z952,Z952⟩,⟨Z2006,Z6112,Z2006,Z2006⟩,⟨(R u113 Z2940 113),Z6719,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3982 u20 20),(R Z7503 u88 88),(R u79 Z343 79)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5267 u20 20),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2316,Z6246,Z2316,Z2316⟩,⟨Z3195,(R Z6881 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4400 u26 26) u90 90) u107 107),Z7684,(R u15 Z530 15)⟩,⟨Z1470,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z7051 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),(R Z4781 u20 20),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5986,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2750 u118 118),(R (R Z6561 u98 98) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3553,(R Z7178 u98 98),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7190,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4807 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5992 u98 98),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6567 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3760,(R Z7308 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z966,(R Z5050 u76 76),Z966,Z966⟩,⟨Z2027,Z6121,Z2027,Z2027⟩,⟨(R u113 Z2956 113),Z6731,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z4006,(R (R Z7510 u88 88) u118 118),Z354⟩,⟨Z1248,(R (R Z5309 u20 20) u112 112),Z1248,Z1248⟩,⟨Z2341,Z6260,Z2341,Z2341⟩,⟨Z3201,Z6889,Z3201,Z3201⟩⟩,⟨⟨Z567,(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z7690 u98 98),Z567⟩,⟨Z1480,Z5701,Z1480,Z1480⟩,⟨(R u49 Z2544 49),Z6440,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,Z7065,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7212 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4838,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6024 u118 118),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2840 127),Z6603,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R Z7355 u98 98),(R u1 Z213 1)⟩,⟨(R Z1021 u88 88),(R (R (R Z5109 u26 26) u90 90) u107 107),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2066,Z6158,Z2066,Z2066⟩,⟨(R u63 Z3024 63),Z6767,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z379,(R (R Z4133 u26 26) u90 90),(R (R Z7530 u88 88) u98 98),Z379⟩,⟨Z1345,Z5453,Z1345,Z1345⟩,⟨(R u106 Z2381 106),(R Z6311 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3235 63),(R Z6930 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4472,Z7731,(R u15 Z630 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5854 u107 107),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),Z6480,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R Z7091 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7247,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4903 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,⟨Z2872,Z6644,Z2872,Z2872⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3847,(R Z7408 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),Z5191,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2128,Z6192,Z2128,Z2128⟩,⟨(R Z3095 u44 44),(R Z6816 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4222 u20 20),(R (R Z7562 u88 88) u118 118),(R u1 Z424 1)⟩,⟨Z1389,(R (R Z5521 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2476 u44 44),(R Z6358 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),Z6989,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z678,Z4646,(R (R Z7766 u98 98) u118 118),Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5910,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z6512,Z2652,Z2652⟩,⟨Z3488,Z7120,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7275,(R u65 Z115 65)⟩,⟨Z935,(R (R (R Z4952 u26 26) u76 76) u90 90),Z935,Z935⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6095 u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R Z2910 u88 88),(R Z6702 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,(R Z7486 u118 118),(R u15 Z314 15)⟩,⟨Z1167,(R (R (R Z5232 u20 20) u26 26) u90 90),Z1167,Z1167⟩,⟨(R Z2210 u44 44),Z6221,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6837 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4371 u26 26) u90 90),(R Z7645 u98 98),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z5564 u26 26) u90 90) u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2525 113),(R (R Z6393 u88 88) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7037,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z715,(R (R Z4754 u26 26) u90 90),Z715,Z715⟩,⟨Z1655,Z5968,Z1655,Z1655⟩,⟨(R u49 Z2707 49),(R Z6543 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7156 u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3581,Z7198,(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z4814 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),Z5999,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6575,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z183 100),Z3764,(R Z7317 u88 88),(R u100 Z183 100)⟩,⟨Z999,(R Z5060 u20 20),Z999,Z999⟩,⟨Z2038,Z6128,Z2038,Z2038⟩,⟨Z2966,Z6744,Z2966,Z2966⟩⟩,⟨⟨Z363,(R Z4028 u107 107),(R Z7516 u88 88),Z363⟩,⟨Z1273,(R (R Z5419 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3215,(R Z6899 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z577,(R (R Z4411 u26 26) u90 90),(R Z7696 u98 98),Z577⟩,⟨Z1490,Z5746,Z1490,Z1490⟩,⟨(R u49 Z2548 49),Z6452,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7224,Z35⟩,⟨(R u15 Z764 15),(R Z4855 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1863 100),Z6030,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2849 127),Z6616,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7363,(R u65 Z227 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,(R Z6164 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3035 63),Z6781,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4142,(R Z7539 u88 88),(R Z400 u88 88)⟩,⟨Z1355,(R Z5496 u107 107),Z1355,Z1355⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6336,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3248 127),(R (R Z6949 u88 88) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4524,(R Z7740 u98 98),(R u79 Z646 79)⟩,⟨Z1530,(R (R Z5864 u112 112) u124 124),Z1530,Z1530⟩,⟨(R u49 Z2609 49),Z6490,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z7095,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7253 u98 98),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4913 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1905 102),Z6067,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2878,Z6652,Z2878,Z2878⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3858,Z7427,(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5210 u20 20),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6199,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3125 63),Z6821,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4238 u20 20) u112 112),(R (R Z7566 u88 88) u118 118),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5531 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R (R Z6364 u88 88) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z6999 u98 98) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4706,(R Z7792 u118 118),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5942,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6527 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3495,(R Z7126 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7281 u118 118),(R u65 Z126 65)⟩,⟨(R Z939 u20 20),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1983,Z6100,Z1983,Z1983⟩,⟨(R u49 Z2920 49),Z6707,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3884,(R (R Z7491 u88 88) u98 98),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z5244 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R Z6228 u118 118),Z2300,Z2300⟩,⟨Z3177,(R Z6844 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4377 u26 26) u90 90),Z7653,(R (R Z506 u76 76) u90 90)⟩,⟨Z1453,(R (R (R Z5576 u26 26) u90 90) u107 107),Z1453,Z1453⟩,⟨(R u113 Z2530 113),(R Z6399 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨Z719,Z4767,Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5974 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6548 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7168 u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7202 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R (R Z4821 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1797 100),Z6007,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2815 63),Z6587,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R Z7333 u98 98),(R u1 Z195 1)⟩,⟨Z1006,(R (R Z5069 u20 20) u112 112),Z1006,Z1006⟩,⟨(R (R Z2051 u36 36) u38 38),Z6135,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6751,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z367,(R (R (R Z4065 u26 26) u76 76) u90 90),(R Z7521 u88 88),Z367⟩,⟨(R Z1282 u90 90),(R (R Z5426 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,(R Z6288 u118 118),Z2352,Z2352⟩,⟨(R Z3224 u118 118),(R Z6907 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4416 u26 26) u90 90) u124 124),Z7714,(R Z589 u44 44)⟩,⟨Z1497,(R Z5823 u107 107),Z1497,Z1497⟩,⟨(R u113 Z2569 113),Z6458,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z7075,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7229,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R Z4881 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,Z6036,Z1885,Z1885⟩,⟨Z2859,(R Z6623 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7395 u118 118),(R u65 Z239 65)⟩,⟨(R u86 Z1052 86),Z5137,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2102,Z6176,Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4170,(R Z7545 u88 88),(R Z404 u88 88)⟩,⟨Z1364,Z5507,Z1364,Z1364⟩,⟨Z2401,(R Z6343 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4544,(R Z7748 u98 98),(R u79 Z657 79)⟩,⟨(R u86 Z1540 86),(R Z5870 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2624 113),(R Z6495 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3454,Z7109,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7258,(R u1 Z90 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4920 u76 76),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1954 102),Z6079,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2884,(R Z6667 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3864,Z7441,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1130,(R (R Z5220 u20 20) u124 124),Z1130,Z1130⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6206,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3136 63),(R Z6827 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4252 u20 20),(R Z7628 u118 118),(R u65 Z452 65)⟩,⟨Z1413,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2514 49),(R Z6373 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7007 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,(R (R Z4734 u20 20) u76 76),(R Z7821 u118 118),Z693⟩,⟨Z1629,Z5956,Z1629,Z1629⟩,⟨(R u100 Z2685 100),(R Z6534 u98 98),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3501,(R (R Z7135 u98 98) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z7290 u118 118),Z139⟩,⟨Z949,(R (R (R Z4974 u26 26) u76 76) u90 90),Z949,Z949⟩,⟨Z1993,Z6108,Z1993,Z1993⟩,⟨(R u49 Z2929 49),(R Z6712 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3918 u26 26) u90 90),(R (R Z7499 u88 88) u118 118),(R u79 Z335 79)⟩,⟨Z1191,(R (R Z5264 u20 20) u112 112),Z1191,Z1191⟩,⟨Z2304,Z6236,Z2304,Z2304⟩,⟨Z3188,(R Z6867 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4389 u26 26) u90 90),(R Z7671 u118 118),(R u15 Z518 15)⟩,⟨Z1464,(R (R Z5580 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6406,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z7046,Z3324,Z3324⟩⟩,⟨⟨Z723,(R Z4773 u20 20),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6558 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3546,(R Z7172 u118 118),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R Z7206 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z4825 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6019,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2826 63),(R Z6595 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,Z7346,(R u1 Z206 1)⟩,⟨Z1016,(R (R Z5102 u26 26) u90 90),Z1016,Z1016⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6144,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6757,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z374,(R Z4078 u76 76),(R (R Z7525 u88 88) u98 98),Z374⟩,⟨Z1287,(R (R Z5430 u26 26) u90 90),Z1287,Z1287⟩,⟨(R (R Z2370 u38 38) u42 42),Z6298,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3228 u118 118),Z6916,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4420 u26 26) u90 90),Z7720,(R u15 Z619 15)⟩,⟨Z1504,(R Z5830 u124 124),Z1504,Z1504⟩,⟨Z2594,Z6466,Z2594,Z2594⟩,⟨Z3399,(R Z7083 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z7238 u98 98),(R u1 Z43 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4898 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1892 u38 38),(R Z6046 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2865,Z6632,Z2865,Z2865⟩⟩,⟨⟨Z258,Z3831,(R (R Z7401 u88 88) u98 98),Z258⟩,⟨Z1063,Z5184,Z1063,Z1063⟩,⟨(R Z2108 u42 42),Z6184,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3082,(R (R Z6804 u88 88) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4198 u20 20) u26 26) u90 90),(R (R Z7550 u88 88) u118 118),(R u1 Z411 1)⟩,⟨Z1375,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6972 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,(R Z4628 u107 107),(R Z7753 u98 98),Z669⟩,⟨(R Z1549 u90 90),Z5886,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2635 113),Z6504,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7114,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7265,(R u1 Z101 1)⟩,⟨(R u86 Z903 86),(R (R Z4926 u20 20) u76 76),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6090,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R Z2906 u118 118),(R Z6693 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,Z7471,(R u15 Z302 15)⟩,⟨Z1150,(R (R (R Z5227 u20 20) u26 26) u90 90),Z1150,Z1150⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6212,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3152 127),Z6832,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z470,(R (R Z4316 u26 26) u90 90),Z7640,Z470⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5560 u26 26) u90 90) u107 107),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),(R Z6380 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7021,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,(R Z4740 u76 76),Z7831,Z702⟩,⟨Z1645,Z5962,Z1645,Z1645⟩,⟨Z2700,(R Z6539 u98 98),Z2700,Z2700⟩,⟨Z3517,Z7149,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,Z7295,(R Z163 u36 36)⟩,⟨Z960,(R (R (R Z4978 u26 26) u76 76) u90 90),Z960,Z960⟩,⟨Z2007,(R Z6114 u88 88),Z2007,Z2007⟩,⟨(R u113 Z2943 113),Z6720,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3993 u26 26) u90 90),(R Z7504 u88 88),(R u79 Z344 79)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5288 u20 20) u112 112),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2318,Z6248,Z2318,Z2318⟩,⟨Z3196,(R Z6883 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4402 u26 26) u90 90),(R Z7685 u118 118),(R u15 Z531 15)⟩,⟨Z1471,(R (R (R Z5584 u26 26) u90 90) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6424,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7052,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4782 u20 20) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5987,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2755,(R (R Z6562 u98 98) u118 118),Z2755,Z2755⟩,⟨Z3555,Z7179,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7192 u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4809 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6568 u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z173,Z3761,(R Z7309 u88 88),Z173⟩,⟨Z967,(R (R Z5053 u76 76) u112 112),Z967,Z967⟩,⟨Z2028,Z6122,Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z6736,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z356,Z4008,(R (R Z7512 u88 88) u98 98),Z356⟩,⟨Z1254,(R (R Z5310 u20 20) u124 124),Z1254,Z1254⟩,⟨Z2342,Z6264,Z2342,Z2342⟩,⟨Z3209,Z6890,Z3209,Z3209⟩⟩,⟨⟨Z568,(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7693 u98 98),Z568⟩,⟨Z1481,(R Z5704 u112 112),Z1481,Z1481⟩,⟨(R u49 Z2545 49),(R Z6444 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,(R Z7066 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R (R Z7213 u88 88) u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4848,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1854 100),Z6026,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R Z7358 u98 98),(R u65 Z221 65)⟩,⟨(R Z1022 u88 88),(R (R Z5110 u26 26) u90 90),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6159,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u63 Z3025 63),Z6768,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z383,(R (R Z4134 u26 26) u90 90),(R Z7532 u88 88),Z383⟩,⟨Z1349,(R Z5458 u107 107),Z1349,Z1349⟩,⟨(R u102 Z2382 102),(R Z6312 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R Z6944 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4482,(R Z7734 u98 98),(R u15 Z633 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5857 u107 107) u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2606 49),Z6482,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3418,(R Z7092 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R Z7248 u98 98),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R Z6062 u98 98),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2873,(R Z6647 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3848,(R (R Z7409 u88 88) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1119 86),(R Z5192 u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2135 u107 107),(R Z6194 u98 98),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3096 u44 44),Z6818,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4224 u20 20),(R Z7563 u88 88),(R u1 Z426 1)⟩,⟨Z1390,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1390,Z1390⟩,⟨(R Z2477 u44 44),(R Z6360 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3262 127),(R Z6992 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z682,(R (R Z4680 u107 107) u112 112),(R Z7767 u98 98),Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5915 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,Z6520,Z2658,Z2658⟩,⟨Z3489,Z7121,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R Z7276 u118 118),(R u65 Z116 65)⟩,⟨Z936,(R Z4955 u76 76),Z936,Z936⟩,⟨Z1977,(R Z6096 u118 118),Z1977,Z1977⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6703 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R Z7488 u118 118),(R u15 Z315 15)⟩,⟨Z1168,(R (R (R (R Z5233 u20 20) u26 26) u90 90) u124 124),Z1168,Z1168⟩,⟨(R Z2212 u44 44),Z6222,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),Z6838,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4372 u26 26) u90 90),(R Z7648 u98 98),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5565 u26 26) u90 90),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2526 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7038,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z716,Z4757,Z716,Z716⟩,⟨(R Z1656 u88 88),Z5970,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2712 49),(R Z6544 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,Z7157,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,Z7199,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z4815 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),Z6000,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),Z6576,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3765,(R (R Z7318 u88 88) u118 118),(R u100 Z186 100)⟩,⟨Z1000,(R Z5062 u20 20),Z1000,Z1000⟩,⟨Z2039,(R Z6130 u98 98),Z2039,Z2039⟩,⟨Z2976,(R Z6746 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z364,(R Z4034 u112 112),(R Z7518 u88 88),Z364⟩,⟨Z1274,(R (R Z5420 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨Z3216,Z6900,Z3216,Z3216⟩⟩,⟨⟨Z579,(R (R (R Z4413 u26 26) u90 90) u124 124),Z7702,Z579⟩,⟨Z1494,(R Z5747 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R Z6454 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7225 u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4857 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6031,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2850 127),Z6618,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7366,(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),(R (R Z5114 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,Z6168,Z2095,Z2095⟩,⟨(R u63 Z3036 63),Z6782,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z401,Z4146,(R Z7542 u88 88),Z401⟩,⟨Z1356,Z5502,Z1356,Z1356⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6338,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3249 127),(R Z6952 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4532 u107 107),(R Z7741 u98 98),(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),(R Z5866 u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2610 49),Z6492,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z7105 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3680,(R Z7254 u98 98),(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),Z6068,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,Z6660,Z2880,Z2880⟩⟩,⟨⟨(R u102 Z286 102),Z3860,(R Z7434 u98 98),(R u102 Z286 102)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5211 u20 20),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u106 Z2168 106),Z6200,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3126 63),Z6822,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4240 u20 20) u112 112),Z7585,(R u65 Z441 65)⟩,⟨Z1400,(R (R Z5534 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R Z6368 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7000 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,(R Z4709 u112 112),(R Z7794 u118 118),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5946 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6528 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3496,Z7127,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7287,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1984,Z6102,Z1984,Z1984⟩,⟨(R u49 Z2921 49),Z6708,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R Z7494 u88 88),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R (R Z5245 u20 20) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2301,Z6230,Z2301,Z2301⟩,⟨Z3182,(R (R Z6846 u98 98) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z512,(R (R Z4378 u26 26) u90 90),Z7660,Z512⟩,⟨Z1454,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1454,Z1454⟩,⟨(R u113 Z2531 113),(R Z6400 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7043 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z720,(R Z4769 u20 20),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5975 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2724,(R Z6554 u98 98),Z2724,Z2724⟩,⟨Z3542,Z7169,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7203 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1798 100),Z6008,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2820 63),Z6588,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3793,Z7336,(R u1 Z199 1)⟩,⟨Z1010,(R (R Z5071 u20 20) u124 124),Z1010,Z1010⟩,⟨(R (R Z2052 u36 36) u38 38),Z6136,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6752,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z369,(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R Z7522 u88 88) u98 98),Z369⟩,⟨(R Z1283 u90 90),(R (R (R Z5427 u26 26) u90 90) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,Z6292,Z2358,Z2358⟩,⟨(R Z3225 u118 118),Z6910,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4417 u26 26) u90 90),Z7715,(R Z590 u44 44)⟩,⟨Z1499,(R (R Z5824 u107 107) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2571 113),Z6459,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3392,Z7079,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7231,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4882,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,Z6040,Z1886,Z1886⟩,⟨Z2860,(R Z6624 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z244,Z3828,(R Z7397 u118 118),Z244⟩,⟨(R u86 Z1053 86),(R Z5144 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2104 u42 42),(R Z6178 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6794 u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4174 u112 112),(R Z7546 u88 88),(R Z405 u88 88)⟩,⟨Z1366,(R (R Z5509 u26 26) u90 90),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6344 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),Z6964,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4546 u124 124),(R Z7750 u98 98),(R u79 Z658 79)⟩,⟨(R u86 Z1541 86),(R (R Z5871 u112 112) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2632 113),(R Z6496 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,Z7110,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7259,(R u1 Z91 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4922 u20 20) u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1959 102),Z6080,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2885,(R Z6668 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3866,(R Z7446 u98 98),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1135,(R (R (R Z5222 u20 20) u26 26) u90 90),Z1135,Z1135⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6207,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3137 63),Z6828,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R (R Z4313 u26 26) u90 90),(R Z7633 u98 98),Z455⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5539 u26 26) u90 90),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6376 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7018,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z4736 u76 76),(R Z7828 u118 118),Z694⟩,⟨Z1630,Z5958,Z1630,Z1630⟩,⟨(R u100 Z2689 100),(R Z6535 u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3503,(R Z7136 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z7291,Z141⟩,⟨Z950,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z950,Z950⟩,⟨Z2001,Z6110,Z2001,Z2001⟩,⟨(R u49 Z2930 49),Z6713,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3919 u26 26) u90 90),(R Z7501 u88 88),(R u79 Z340 79)⟩,⟨Z1192,(R Z5265 u20 20),Z1192,Z1192⟩,⟨Z2314,(R Z6240 u88 88),Z2314,Z2314⟩,⟨Z3191,(R Z6872 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4392 u26 26) u90 90),Z7682,(R u15 Z519 15)⟩,⟨Z1465,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z6410 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7049,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R Z4776 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5984,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6559 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3547,(R Z7174 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7208 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4827,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1850 100),Z6020,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2829,(R Z6596 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z207 1),Z3799,Z7350,(R u1 Z207 1)⟩,⟨(R Z1017 u88 88),(R (R Z5103 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u102 Z2059 102),Z6148,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3018,Z6758,Z3018,Z3018⟩⟩,⟨⟨Z375,(R (R Z4098 u76 76) u107 107),(R (R Z7527 u88 88) u98 98),Z375⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),Z6302,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3229 u118 118),Z6923,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4438,Z7727,(R u15 Z620 15)⟩,⟨Z1510,(R Z5834 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z6467,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z7084 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7241,(R u1 Z44 1)⟩,⟨Z811,(R Z4900 u112 112),Z811,Z811⟩,⟨(R Z1893 u38 38),(R Z6048 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2866,Z6639,Z2866,Z2866⟩⟩,⟨⟨(R Z268 u22 22),Z3832,(R Z7403 u88 88),(R Z268 u22 22)⟩,⟨Z1075,(R Z5185 u124 124),Z1075,Z1075⟩,⟨(R u106 Z2115 106),Z6186,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R Z6805 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4199 u20 20) u26 26) u90 90),(R Z7551 u88 88),(R u1 Z414 1)⟩,⟨Z1376,(R (R Z5518 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6352 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z6975,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4630,(R (R Z7757 u98 98) u118 118),Z671⟩,⟨Z1553,Z5890,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6507,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z7115,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,Z7269,(R u1 Z103 1)⟩,⟨(R Z914 u90 90),(R (R Z4932 u20 20) u76 76),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6091,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6695 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,Z7473,(R u15 Z305 15)⟩,⟨Z1151,(R (R (R (R Z5229 u20 20) u26 26) u90 90) u107 107),Z1151,Z1151⟩,⟨Z2203,Z6218,Z2203,Z2203⟩,⟨(R u127 Z3153 127),Z6833,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4328,(R Z7641 u118 118),(R Z481 u42 42)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5561 u26 26) u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u49 Z2520 49),(R Z6386 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3274 63),Z7031,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z704,(R Z4748 u76 76),(R Z7832 u118 118),Z704⟩,⟨Z1651,Z5963,Z1651,Z1651⟩,⟨(R u49 Z2701 49),(R Z6540 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3519,(R Z7150 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3756,Z7296,(R (R Z164 u20 20) u36 36)⟩,⟨Z961,(R (R Z5008 u76 76) u112 112),Z961,Z961⟩,⟨Z2016,(R Z6115 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6724,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3994 u26 26) u90 90),(R Z7505 u88 88),(R u79 Z346 79)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5289 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2319,Z6252,Z2319,Z2319⟩,⟨Z3197,Z6884,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4404 u26 26) u90 90),(R Z7687 u118 118),(R u79 Z550 79)⟩,⟨Z1473,(R (R Z5585 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2541,Z6428,Z2541,Z2541⟩,⟨Z3342,Z7056,Z3342,Z3342⟩⟩,⟨⟨(R u15 Z735 15),(R Z4783 u20 20),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5988,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,(R (R Z6563 u98 98) u118 118),Z2764,Z2764⟩,⟨Z3559,Z7185,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7194,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4811 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,Z5995,Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),Z6571,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u100 Z177 100),Z3762,(R Z7313 u88 88),(R u100 Z177 100)⟩,⟨Z969,(R (R Z5054 u76 76) u124 124),Z969,Z969⟩,⟨Z2029,Z6124,Z2029,Z2029⟩,⟨Z2961,Z6737,Z2961,Z2961⟩⟩,⟨⟨Z359,Z4017,(R Z7514 u88 88),Z359⟩,⟨(R Z1259 u26 26),(R Z5311 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,Z6268,Z2343,Z2343⟩,⟨Z3210,(R Z6891 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z573,(R (R Z4409 u26 26) u90 90),(R Z7694 u98 98),Z573⟩,⟨Z1482,Z5706,Z1482,Z1482⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7067,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7214 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4851,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6027,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R Z7359 u98 98),(R u65 Z225 65)⟩,⟨Z1023,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1023,Z1023⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6160,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u63 Z3030 63),(R Z6777 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z392,(R (R Z4135 u26 26) u90 90),(R Z7536 u88 88),Z392⟩,⟨Z1350,(R Z5460 u112 112),Z1350,Z1350⟩,⟨(R u102 Z2383 102),Z6316,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R Z6947 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R Z7737 u98 98),(R u15 Z634 15)⟩,⟨(R u86 Z1528 86),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2607 49),(R Z6486 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3420,(R (R Z7093 u88 88) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R Z7249 u98 98),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4908 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1900 102),(R Z6063 u98 98),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2874,(R Z6648 u118 118),Z2874,Z2874⟩⟩,⟨⟨(R u102 Z277 102),Z3849,(R Z7410 u88 88),(R u102 Z277 102)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R (R Z5208 u20 20) u26 26) u90 90),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6196 u98 98),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6819 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4232 u20 20) u107 107),(R (R Z7564 u88 88) u118 118),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z5529 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2478,(R (R Z6362 u88 88) u98 98),Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z6994 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z684,(R Z4684 u107 107),(R (R Z7768 u98 98) u118 118),Z684⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5918,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),Z6522,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,Z7122,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7277,(R u65 Z117 65)⟩,⟨Z937,(R Z4963 u76 76),Z937,Z937⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨Z2912,(R Z6704 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R Z7489 u88 88),(R u15 Z317 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z5234 u20 20) u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),Z6224,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),(R Z6841 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4374 u26 26) u90 90),(R Z7649 u98 98),(R u106 Z492 106)⟩,⟨Z1447,(R (R (R (R Z5573 u26 26) u90 90) u107 107) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7039 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z717,Z4763,Z717,Z717⟩,⟨(R Z1657 u88 88),Z5971,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2713 49),(R Z6546 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3536,(R Z7161 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R Z7200 u118 118),(R u1 Z10 1)⟩,⟨(R u79 Z748 79),(R (R Z4818 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6003,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2811 63),Z6579,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3769,(R Z7319 u88 88),(R Z188 u76 76)⟩,⟨Z1004,(R Z5065 u20 20),Z1004,Z1004⟩,⟨Z2040,(R Z6131 u98 98),Z2040,Z2040⟩,⟨(R Z2986 u42 42),Z6747,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z365,Z4038,(R Z7519 u88 88),Z365⟩,⟨Z1277,(R (R Z5423 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2348,Z6283,Z2348,Z2348⟩,⟨Z3219,Z6904,Z3219,Z3219⟩⟩,⟨⟨Z586,(R (R (R Z4414 u26 26) u90 90) u124 124),(R Z7703 u118 118),Z586⟩,⟨Z1495,(R Z5750 u124 124),Z1495,Z1495⟩,⟨(R u49 Z2550 49),(R Z6455 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R Z7072 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7227,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4877 u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z6032,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u127 Z2852 127),Z6619,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3820,(R Z7368 u118 118),(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),Z5116,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z6172,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6786,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4148,(R Z7543 u88 88),(R Z402 u88 88)⟩,⟨Z1361,(R Z5503 u112 112),Z1361,Z1361⟩,⟨(R u106 Z2393 106),Z6340,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3250 127),(R Z6955 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4536,(R Z7745 u98 98),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),Z5867,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2621 113),(R Z6493 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z7107,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7255 u98 98) u118 118),Z88⟩,⟨Z864,(R (R Z4917 u76 76) u112 112),Z864,Z864⟩,⟨Z1923,Z6071,Z1923,Z1923⟩,⟨Z2882,Z6663,Z2882,Z2882⟩⟩,⟨⟨(R u86 Z287 86),Z3861,Z7436,(R u86 Z287 86)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R Z5218 u20 20) u112 112),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u106 Z2169 106),Z6202,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),Z6825,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4244 u20 20),(R Z7590 u98 98),(R u65 Z446 65)⟩,⟨Z1401,(R (R (R Z5536 u26 26) u90 90) u107 107),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6370 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7002,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4710 u112 112),(R Z7796 u118 118),Z691⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R u100 Z2679 100),Z6530,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3498,(R Z7130 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7288 u118 118),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4971 u26 26) u76 76) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,Z6104,Z1989,Z1989⟩,⟨(R u49 Z2926 49),(R Z6710 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R Z7497 u88 88),(R u79 Z331 79)⟩,⟨Z1181,(R Z5247 u20 20),Z1181,Z1181⟩,⟨Z2302,Z6231,Z2302,Z2302⟩,⟨Z3184,(R Z6847 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4379 u26 26) u90 90),Z7669,(R u15 Z513 15)⟩,⟨Z1455,(R (R Z5578 u26 26) u90 90),Z1455,Z1455⟩,⟨(R u113 Z2532 113),Z6402,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,Z7044,Z3321,Z3321⟩⟩,⟨⟨Z721,(R (R (R Z4770 u20 20) u26 26) u90 90),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6555 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7170 u118 118),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7204 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R (R Z4823 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1801 100),Z6016,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2821 63),Z6591,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7343 u98 98),(R u1 Z200 1)⟩,⟨Z1011,(R (R Z5088 u26 26) u90 90),Z1011,Z1011⟩,⟨(R (R Z2053 u36 36) u38 38),Z6140,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u106 Z2997 106),Z6753,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z370,(R (R (R Z4067 u26 26) u76 76) u90 90),(R (R Z7523 u88 88) u98 98),Z370⟩,⟨(R Z1285 u90 90),(R (R Z5428 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2364,(R Z6294 u88 88),Z2364,Z2364⟩,⟨Z3226,Z6911,Z3226,Z3226⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4418 u26 26) u90 90),(R Z7716 u118 118),(R Z591 u44 44)⟩,⟨Z1500,(R Z5828 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2576 113),Z6460,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,(R Z7080 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7235,(R u1 Z41 1)⟩,⟨(R u79 Z787 79),(R Z4891 u107 107),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1887,Z6042,Z1887,Z1887⟩,⟨Z2862,Z6628,Z2862,Z2862⟩⟩,⟨⟨Z247,Z3829,(R Z7399 u88 88),Z247⟩,⟨(R u86 Z1057 86),(R Z5178 u107 107),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2105 u42 42),(R Z6180 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,(R Z6795 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z406,Z4186,(R Z7548 u88 88),Z406⟩,⟨Z1369,(R (R Z5510 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6346,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6969 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4548 u124 124),(R Z7751 u98 98),(R u79 Z659 79)⟩,⟨Z1542,(R Z5872 u124 124),Z1542,Z1542⟩,⟨(R u113 Z2633 113),Z6499,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,Z7111,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7262,(R u1 Z92 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R (R Z4923 u20 20) u26 26) u76 76) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1965 102),Z6087,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2891,Z6672,Z2891,Z2891⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3868,(R Z7450 u98 98),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1145,(R (R (R Z5223 u20 20) u26 26) u90 90),Z1145,Z1145⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6208,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6829 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R (R Z4314 u26 26) u90 90),Z7636,Z459⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5540 u26 26) u90 90) u124 124),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2516 49),(R Z6378 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),Z7019,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7829,Z695⟩,⟨Z1631,Z5959,Z1631,Z1631⟩,⟨(R u100 Z2692 100),(R Z6536 u98 98),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3505,Z7142,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z146,Z3742,(R Z7292 u118 118),Z146⟩,⟨Z951,(R (R (R Z4976 u26 26) u76 76) u90 90),Z951,Z951⟩,⟨Z2002,Z6111,Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6714,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,(R (R Z7502 u88 88) u98 98),(R u79 Z341 79)⟩,⟨Z1202,(R (R Z5266 u20 20) u124 124),Z1202,Z1202⟩,⟨Z2315,Z6244,Z2315,Z2315⟩,⟨Z3194,(R Z6879 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4397 u26 26) u90 90) u107 107),(R Z7683 u118 118),(R u15 Z524 15)⟩,⟨Z1468,(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),Z1468,Z1468⟩,⟨(R u113 Z2537 113),(R Z6412 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z7050,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4780 u20 20) u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5985,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6560 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3551,Z7176,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7209 u88 88),(R u65 Z24 65)⟩,⟨Z758,Z4835,Z758,Z758⟩,⟨(R u100 Z1851 100),(R Z6022 u118 118),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R Z7351 u118 118),(R u1 Z211 1)⟩,⟨(R Z1018 u88 88),(R (R Z5104 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u102 Z2060 102),Z6155,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3019 63),(R Z6762 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z377,(R (R Z4100 u76 76) u107 107),(R (R Z7528 u88 88) u98 98),Z377⟩,⟨Z1343,Z5432,Z1343,Z1343⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6306,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3233 63),Z6925,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4458,(R Z7728 u118 118),(R u15 Z621 15)⟩,⟨Z1516,Z5836,Z1516,Z1516⟩,⟨(R u49 Z2596 49),Z6468,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3413,(R (R Z7085 u88 88) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7244,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4901 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z6052,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,Z6640,Z2870,Z2870⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3842,(R Z7404 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1107 86),(R Z5187 u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2116 106),Z6188,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3092 u44 44),Z6807,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4200 u20 20) u26 26) u90 90),(R (R Z7555 u88 88) u118 118),(R u1 Z415 1)⟩,⟨Z1382,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6979,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,(R Z4634 u112 112),(R Z7763 u98 98),Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5898 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6508,Z2645,Z2645⟩,⟨Z3465,(R Z7116 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7272,(R u1 Z104 1)⟩,⟨Z917,(R (R Z4934 u20 20) u76 76),Z917,Z917⟩,⟨(R (R u102 Z1974 102) u118 118),Z6092,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6696 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7483,(R u15 Z308 15)⟩,⟨Z1153,(R (R (R Z5230 u20 20) u26 26) u90 90),Z1153,Z1153⟩,⟨Z2204,Z6219,Z2204,Z2204⟩,⟨(R u127 Z3154 127),Z6835,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4348 u107 107),Z7642,(R (R Z482 u26 26) u42 42)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z5562 u26 26) u90 90) u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2522 49),(R Z6388 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3292 127),(R Z7034 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z707,(R (R Z4749 u76 76) u124 124),(R Z7852 u118 118),Z707⟩,⟨(R Z1653 u88 88),Z5964,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),(R Z6541 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,Z7151,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3758,Z7300,(R (R Z165 u20 20) u36 36)⟩,⟨Z964,(R Z5009 u76 76),Z964,Z964⟩,⟨Z2024,(R Z6116 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2947 113),Z6727,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R (R Z3995 u26 26) u90 90),(R Z7508 u88 88),Z349⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5300 u20 20) u107 107),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2326,(R Z6255 u98 98),Z2326,Z2326⟩,⟨Z3198,Z6885,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4405 u26 26) u90 90) u112 112),(R Z7688 u98 98),(R u79 Z555 79)⟩,⟨Z1478,(R (R (R Z5586 u26 26) u90 90) u124 124),Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6436,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7057,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4799 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5990 u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2774 u38 38),(R (R Z6564 u98 98) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3560,(R Z7186 u118 118),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35364 ok35364)
