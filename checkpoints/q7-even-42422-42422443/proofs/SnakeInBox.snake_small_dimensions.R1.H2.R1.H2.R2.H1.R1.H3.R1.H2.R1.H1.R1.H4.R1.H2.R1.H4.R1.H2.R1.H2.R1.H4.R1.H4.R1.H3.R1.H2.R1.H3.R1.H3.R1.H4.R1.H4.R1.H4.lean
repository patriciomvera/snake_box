import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s34152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 1062957271447273510) (lf 57349)) (node (lf 12550758539) (lf 136347495825424) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 9150566947541339553850) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1062964968028889170) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476885643) (lf 927831143905607708) (lf 972885277557686328) (lf 11476885643)) (node (lf 134702322573461) (lf 9298086838244058185752) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426767385) (lf 118760074371160) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067245757) (lf 846753702739410956) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838675991) (lf 117660831105088) (lf 9002902928456405270596) (lf 5838675991)) (node (lf 35738221977629) (lf 1134992876326748188) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 111063492804644) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7453331363877431509012) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638229) (lf 900805692213133328) (lf 103914654638229) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 7600959377255090946100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 107758515421240) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 108856349229092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 136350381572163) (lf 1098971775351849002) (lf 1204359)) (node (lf 11142328850567594819598) (lf 837753097467314200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973368901) (lf 1117010363385823296) (lf 5973368901) (lf 5973368901)) (node (lf 66528306077753) (lf 1098999263142862940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286285) (lf 109962102112302) (lf 972892974139195448) (lf 1286285)) (node (lf 93696104730989123407855638) (lf 981870486713909276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 891817738975625228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 1062926485121990668) (lf 1007735) (lf 1007735))) (node (node (lf 31338296188949) (lf 1135017068199903304) (lf 1062957271447568452) (lf 31338296188949)) (node (lf 1135011022429913244) (lf 963872580610506798) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047258181) (lf 105015306240038) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 7969885233938512265236) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 136347495284752) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 9150566944242804670516) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 972882535489667132) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 1098981670956531748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1220741) (lf 136350381572112) (lf 972875381952938034) (lf 1220741)) (node (lf 102816619585683) (lf 9150395792063801491480) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241689621) (lf 981894677446475848) (lf 6241689621) (lf 6241689621)) (node (lf 140754200477912) (lf 765688905285795852) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5570453523) (lf 98966986162228) (lf 7453367414664683094076) (lf 5570453523)) (node (lf 11511308769138242404404) (lf 7379517370382741323804) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1567320846287716380) (lf 105013292859412) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105473) (lf 846758097832951828) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 9002956974950468698186) (lf 6107144219)) (node (lf 581699) (lf 1135017065582231598) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 860285396771553322) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 990873288862040084) (lf 3375413) (lf 3375413))) (node (node (lf 2214830097) (lf 981884780365135888) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 1116992771199598646) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 990899676537126980) (lf 16443662547) (lf 16443662547)) (node (lf 3277149) (lf 1062960569982205988) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1646725) (lf 981874339165716504) (lf 9002983983354093436978) (lf 1646725)) (node (lf 29140480991253) (lf 927825091357048856) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 981902374027870294) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 846753699786588172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83417800140907063963435012) (lf 1135014320695902262) (lf 8117513251714218213436) (lf 83417800140907063963435012)) (node (lf 138001394393243) (lf 1116978477548437532) (lf 138001394393243) (lf 138001394393243)) (node (lf 17181671640) (lf 105013293416468) (lf 17181671640) (lf 17181671640)) (node (lf 3293443) (lf 7969795161945964691476) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 83565970915344) (lf 1062968266563846232) (lf 18143888187405)) (node (lf 43435608825863) (lf 7379517383576880857140) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315742795) (lf 882810542271004722) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 93465468026916) (lf 3440961) (lf 3440961))) (node (node (lf 1315106070263537698) (lf 138546787123216) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 1098987168514957382) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342701) (lf 1098976173398310950) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 1062968266563715110) (lf 90119)) (node (lf 1400973) (lf 6641530511643681980440) (lf 1400973) (lf 1400973)) (node (lf 6107586579) (lf 963880277192015936) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 990910678095855704) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 981874339434151964) (lf 1098986069003108408) (lf 1155085)) (node (lf 134152566751380) (lf 981868289167409176) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384921) (lf 860268902083624972) (lf 14564384921) (lf 14564384921)) (node (lf 139104664527069) (lf 7453367388276404027404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893331) (lf 13087146048) (lf 9002920942854914785348) (lf 10268893331)) (node (lf 11658630518499585720348) (lf 900818886352863278) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925351) (lf 118760074313764) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 846758100785922068) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730837) (lf 85769423388688) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868458) (lf 118760074313784) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293515) (lf 120952453529636) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 98966985670672) (lf 882798992432857130) (lf 1597579)) (node (lf 63225878454323) (lf 963853888912736280) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852499027) (lf 136347495825472) (lf 7852499027) (lf 7852499027)) (node (lf 113643749955258445950943320) (lf 134148204068959) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301985295) (lf 10939662382) (lf 1098993765584617528) (lf 5301985295)) (node (lf 135252682399894) (lf 6715425576528734748700) (lf 135252682399894) (lf 135252682399894)) (node (lf 138003542139083) (lf 945860934504169484) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 801722100888141844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210772) (lf 981897979403911246) (lf 9002920943954426413126) (lf 84628054252200188107210772)) (node (lf 516151) (lf 1135009369000722478) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 107764957872166) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 7969903248337021779988) (lf 3244331) (lf 3244331))) (node (node (lf 1319063) (lf 98960341893136) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9298276004821570879540) (lf 1663051) (lf 1663051)) (node (lf 7584211053) (lf 103361073111100) (lf 7584211053) (lf 7584211053)) (node (lf 3359063) (lf 972885277557686308) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 878287699444989976) (lf 1098976173398360114) (lf 13221666949)) (node (lf 8929061901273753084066) (lf 7379517368183718068248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 1135017065582559304) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 1135014320561684532) (lf 8707746011679214305340) (lf 14161191059)) (node (lf 33539064487979) (lf 9297978754052024352796) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 105013293023252) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 1098959680723795988) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 119859854573658) (lf 1098989367538286666) (lf 10537361555)) (node (lf 1630403) (lf 981902372551442478) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 882798991828877354) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211577) (lf 97859890626596) (lf 3211577) (lf 3211577))) (node (node (lf 4362346513) (lf 102258876825616) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 8043681236124437119030) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 1062957277017636932) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 1062964968028782628) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006739467) (lf 1134996726496591896) (lf 882808885621522488) (lf 1006739467)) (node (lf 33538930286613) (lf 1116976278525181976) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068054) (lf 1135024762163953750) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366109) (lf 945832893065134092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657349) (lf 927848738104918074) (lf 972880880585080892) (lf 86321931657349)) (node (lf 7010609527555859234970) (lf 8043681221830785957916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17181638816) (lf 1098959680724262932) (lf 17181638816) (lf 17181638816)) (node (lf 3178765) (lf 846758097833099284) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 83567178874896) (lf 9003074078436385194076) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 837768491032854580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 972882534818578482) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 846774590507466788) (lf 3178821) (lf 3178821))) (node (node (lf 30239724199943) (lf 1117002666804314128) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717199) (lf 102262098100282) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205941) (lf 990902975072010314) (lf 136905641205941) (lf 136905641205941)) (node (lf 3252619) (lf 120952453529638) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 6936777505910978658346) (lf 548883)) (node (lf 1548429) (lf 7379400274593406222360) (lf 1548429) (lf 1548429)) (node (lf 120410953375891) (lf 1135017065582231616) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 1062968272133914712) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206973497100812292) (lf 1116999920441557020) (lf 1062958370958917688) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 9298275989428408090648) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885001) (lf 105012756004876) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131196) (lf 882782499758440460) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 138551552344128) (lf 8707809066472044118084) (lf 12282159251)) (node (lf 103916399665309) (lf 900819985864507438) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 6979837988) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 7453367392674450538516) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939724) (lf 100059182383120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5973286983) (lf 927840486801653812) (lf 5973286983) (lf 5973286983)) (node (lf 1941739) (lf 129749620613176) (lf 1941739) (lf 1941739)) (node (lf 3244369) (lf 882808885621522468) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 13086752784) (lf 9002920928561263624234) (lf 1089541)) (node (lf 92487031301390908245950482) (lf 1134990677302951960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852417045) (lf 8043708267617806041160) (lf 7852417045) (lf 7852417045)) (node (lf 113643749955258445145505848) (lf 6567707499954620760076) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1140973581) (lf 819754099167117364) (lf 1098997064119550008) (lf 1140973581)) (node (lf 35737953558553) (lf 7600869292068403839004) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820241050) (lf 990896930777956364) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105535) (lf 891794094777729044) (lf 2105535) (lf 2105535))) (node (node (lf 10268893333) (lf 1135020368882270286) (lf 8117540278809540624454) (lf 10268893333)) (node (lf 70922862567481) (lf 119852807749678) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443613413) (lf 115461539381286) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 8117513229723985657876) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 981883680853491728) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 837769593765707830) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 1098986069003108388) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1171591) (lf 878304192119652376) (lf 8117414167024857743410) (lf 1171591)) (node (lf 1482805) (lf 9150404799263056248856) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 9150548944137946316878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599019) (lf 1062926485121433612) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 900819991971561526) (lf 891816087292264508) (lf 14161240211)) (node (lf 67623924949035) (lf 837755300114546716) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 882786897200971796) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 7748398204264028389396) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 8707836095766389784658) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 119854284357678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 990896932791222314) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440955) (lf 108856349081636) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 1116994970222805008) (lf 1335331) (lf 1335331)) (node (lf 14832672909) (lf 7896134305132256542774) (lf 14832672909) (lf 14832672909)) (node (lf 8389566579) (lf 909835982755938374) (lf 8389566579) (lf 8389566579)) (node (lf 3211625) (lf 1098997064119549988) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2885902347) (lf 878300893853155356) (lf 972880879511109688) (lf 2885902347)) (node (lf 64325255864341) (lf 8043681219631762702360) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401673) (lf 1135043453861691504) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419804) (lf 1062926485121597452) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6641530511650192507012) (lf 102265521045562) (lf 1062952873401057340) (lf 6641530511650192507012)) (node (lf 9224227823600260169882) (lf 7896134290838605381660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 12818251812) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 945837291111645204) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 981868287690473488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 9297996781644673400884) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 1062954527366152242) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 945853783786012708) (lf 3293509) (lf 3293509))) (node (node (lf 10847144907794593103878) (lf 1135020364117164048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130855776895118) (lf 900822187572265018) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135043461982863540) (lf 1098989372571549770) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3449251) (lf 891816085010481190) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 100066497421366) (lf 972870983906426922) (lf 1204357)) (node (lf 25841409253391) (lf 9150287705672744402968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1117005965339246656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 1098997064119607384) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 100066497314862) (lf 990902974870536248) (lf 10537246859)) (node (lf 65424767508519) (lf 85766202310684) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 105012756152332) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 909804097522712588) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429905047) (lf 981894680869027912) (lf 8707836088069808390212) (lf 14429905047)) (node (lf 139100906021021) (lf 1116992771199516718) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 129749620613156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 882786897804951572) (lf 3260709) (lf 3260709))) (node (node (lf 270359) (lf 113254932529168) (lf 270359) (lf 270359)) (node (lf 7047028805) (lf 963869283820683316) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 891817742196850748) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 972880879511109668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 117660831105040) (lf 1098971775352242218) (lf 2483200005)) (node (lf 133602945179827) (lf 7600869289869380583448) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852466245) (lf 8043744296414825070664) (lf 7852466245) (lf 7852466245)) (node (lf 1153058410315284696) (lf 7748299120674179547148) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422724115) (lf 963869287243235380) (lf 129749620686904) (lf 3422724115)) (node (lf 66524816023605) (lf 9150395794262824747036) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369947) (lf 1062954524816015372) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 81370840072212) (lf 2023663) (lf 2023663))) (node (node (lf 14563942553) (lf 117660831318102) (lf 1098987168515031110) (lf 14563942553)) (node (lf 11806492703664705601568) (lf 927851479636181038) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 129755190755366) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 8117540251321749930004) (lf 3195187) (lf 3195187))) (node (node (lf 1564815) (lf 100059853537296) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 927841584031465526) (lf 13893197963) (lf 13893197963)) (node (lf 8255332403) (lf 945863680263340100) (lf 8255332403) (lf 8255332403)) (node (lf 3440987) (lf 1062958370958917668) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355901063) (lf 927831143637172248) (lf 7969876243231931924530) (lf 13355901063)) (node (lf 64325255864371) (lf 8043618169236979400728) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415315) (lf 9298140911126400680014) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 7231889365801174908940) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 981884785264377910) (lf 7969903270327254335548) (lf 29139004497941)) (node (lf 94905178124558541550600218) (lf 927827290380304412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 945837291984273428) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 6936777493816350752788) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 138551552344176) (lf 1098993765584797778) (lf 14698373275)) (node (lf 1026930679425286276) (lf 138546787516462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 105015306289202) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277117) (lf 93462246801444) (lf 3277117) (lf 3277117))) (node (node (lf 417827) (lf 117653516058640) (lf 417827) (lf 417827)) (node (lf 120959836651660) (lf 963870383332311094) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727329300533) (lf 108864469794886) (lf 68727329300533) (lf 68727329300533)) (node (lf 3342697) (lf 129749620686884) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11476770955) (lf 89620667170844) (lf 1098981670956531768) (lf 11476770955)) (node (lf 64324987297813) (lf 7896134288639582126104) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882073) (lf 12818571320) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852565098911132447113276) (lf 7453331359479384997900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810733704834072708) (lf 109962102112320) (lf 7969885260326791331908) (lf 810733704834072708)) (node (lf 68723839311931) (lf 9298086840443081441308) (lf 68723839311931) (lf 68723839311931)) (node (lf 942147) (lf 107764957872164) (lf 942147) (lf 942147)) (node (lf 3408153) (lf 1062930883168108564) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 85764994203664) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 981883680853590068) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1098976173398679602) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 1062947375842476068) (lf 3227975) (lf 3227975))) (node (node (lf 58827831894059) (lf 1135024762163740688) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948817) (lf 9298086856935755857978) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 990907379560972370) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 1098981670956531750) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 1098986069003108390) (lf 90117)) (node (lf 15772115115) (lf 138546787516432) (lf 15772115115) (lf 15772115115)) (node (lf 7718232147) (lf 1135009369001164858) (lf 7718232147) (lf 7718232147)) (node (lf 7986667575) (lf 1098993765584617535) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 927848736091652124) (lf 990899676335603768) (lf 13624369291)) (node (lf 134702859460757) (lf 8043744270026546003992) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691900403601495359512) (lf 120959097626716) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224719085) (lf 8707709956493916209164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691175943) (lf 119857706909760) (lf 7748542345840383574084) (lf 3691175943)) (node (lf 68723839311925) (lf 9298275991627431346204) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 111057050353700) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7748479269057321205780) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682645) (lf 927827290380009488) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 7896107282434980642868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 111063492804664) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 111055640920100) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 89620398407696) (lf 7231970447087142141994) (lf 1335431)) (node (lf 1466419) (lf 83567179055128) (lf 1466419) (lf 1466419)) (node (lf 7852466259) (lf 119854284357696) (lf 7852466259) (lf 7852466259)) (node (lf 66528305946681) (lf 129755190755432) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1171471) (lf 113260637044782) (lf 990907372917112888) (lf 1171471)) (node (lf 104465887019158) (lf 85769423536156) (lf 104465887019158) (lf 104465887019158)) (node (lf 104576584825607806998102042) (lf 891789698409218060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007711) (lf 1098955282677825548) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846101) (lf 1135017070347386952) (lf 1098986069003403332) (lf 48932092846101)) (node (lf 1564735) (lf 981886979388424238) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 12818251814) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 891794097059708948) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 138546786975760) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 9298140896832749518900) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 990896933999181884) (lf 16040911055) (lf 16040911055)) (node (lf 3375445) (lf 891820483057057828) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1613957) (lf 136352529055760) (lf 990889780730855474) (lf 1613957)) (node (lf 133603213631667) (lf 9297969744653746339864) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852498965) (lf 9150566955237920948296) (lf 7852498965) (lf 7852498965)) (node (lf 140754200461528) (lf 801717702841630732) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10134659219) (lf 1116999922052169780) (lf 7969876248729490063420) (lf 10134659219)) (node (lf 11511308765289750364184) (lf 7896026204447548293148) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1810651) (lf 81370236092436) (lf 1810651) (lf 1810651)) (node (lf 8658067577) (lf 882786895388786708) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 119854284357667) (lf 972888577166475338) (lf 3959644179)) (node (lf 614467) (lf 981897974504865838) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 105014769418282) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 9003001981259928535060) (lf 3424565) (lf 3424565))) (node (node (lf 4362346525) (lf 100063074762768) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1135007169977516086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 107759119401023) (lf 16443662515) (lf 16443662515)) (node (lf 3342685) (lf 972892974139195428) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1646745) (lf 981891931351760920) (lf 9003001997752602951730) (lf 1646745)) (node (lf 64324987412517) (lf 963853888912883736) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 882782497342423052) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657363) (lf 102265520652346) (lf 945859282820808764) (lf 86321931657363)) (node (lf 138001260109995) (lf 1134992876326354972) (lf 138001260109995) (lf 138001260109995)) (node (lf 14765719712) (lf 81370840555540) (lf 14765719712) (lf 14765719712)) (node (lf 3318163) (lf 801722104512135188) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477261) (lf 810731499300257808) (lf 1098997064119681112) (lf 33537319477261)) (node (lf 56630687899719) (lf 819754095744565300) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742763) (lf 882803389875388466) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 1062942977795899428) (lf 3506497) (lf 3506497))) (node (node (lf 1315106069256880132) (lf 963880277192015888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302214727) (lf 900822184887844922) (lf 5302214727) (lf 5302214727)) (node (lf 139104664576181) (lf 945866978798223434) (lf 139104664576181) (lf 139104664576181)) (node (lf 3285391) (lf 103358120001574) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3408255) (lf 1098997064119549990) (lf 155655)) (node (lf 1941675) (lf 6715317487938654404632) (lf 1941675) (lf 1941675)) (node (lf 7718199315) (lf 981894675969933376) (lf 7718199315) (lf 7718199315)) (node (lf 16712130743) (lf 990910671653404760) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944059559947) (lf 981891931620196380) (lf 972886377069330488) (lf 15944059559947)) (node (lf 1098981675319574676) (lf 9298140881439586730008) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043081) (lf 666609717040283660) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664527037) (lf 7748515293456293724172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893319) (lf 136350381572160) (lf 7969939303522319876164) (lf 10268893319)) (node (lf 11658900736126696767540) (lf 1116991671687872558) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990887) (lf 118753631862820) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8707709960891962720276) (lf 3408159) (lf 3408159))) (node (node (lf 6936696433977169445004) (lf 1116978477548142608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899528773) (lf 9298059832039456702516) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441399517284) (lf 120959097602104) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342667) (lf 6979780644) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 100066497314832) (lf 8707746001783609655338) (lf 1335443)) (node (lf 32439284424723) (lf 981868287690653720) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241804309) (lf 138546787516480) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445950943288) (lf 1099008064269221996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706443) (lf 136350381572142) (lf 990910671452045368) (lf 13892706443)) (node (lf 35737953558581) (lf 6862999529118679597084) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 81367618846740) (lf 2105595) (lf 2105595))) (node (node (lf 10330573028832560988180) (lf 113260637323342) (lf 7969939304621831503942) (lf 10330573028832560988180)) (node (lf 516143) (lf 109955995140142) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 107758515421222) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 909808495569223700) (lf 3309867) (lf 3309867))) (node (node (lf 1319055) (lf 900818886352863248) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 837769590544482358) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 1062954528037240892) (lf 7584211049) (lf 7584211049)) (node (lf 3408215) (lf 990899676335603748) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 89620398587928) (lf 7231970451485188653106) (lf 1105927)) (node (lf 8929043885775664726162) (lf 7600878297068635340824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 9298276015816687157320) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 891789696731217932) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 9002893916859104002108) (lf 12013723795)) (node (lf 67624059232307) (lf 837755296893321244) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853149) (lf 860290892853379092) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 765693304271880212) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 1117012565295038554) (lf 9003074068540780544074) (lf 10537361547)) (node (lf 1663171) (lf 117655261069358) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 891817740988891178) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 3758407716) (lf 3277113) (lf 3277113))) (node (node (lf 10805813401) (lf 900822184887795728) (lf 10805813401) (lf 10805813401)) (node (lf 15906611403) (lf 900819988549009462) (lf 15906611403) (lf 15906611403)) (node (lf 16846315699) (lf 1062957271447494724) (lf 16846315699) (lf 16846315699)) (node (lf 3309923) (lf 1098993765584617508) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1812045835) (lf 1135014318682636312) (lf 891816085010481208) (lf 1812045835)) (node (lf 64325524332597) (lf 1134990677303099416) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108004270018969750) (lf 1117012562409291866) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329366077) (lf 972854491232010252) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516339658901) (lf 963877535123947578) (lf 8707836083671761879100) (lf 99516339658901)) (node (lf 9224227824150620029098) (lf 900805694897848348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 12818104356) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 882786895388934164) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 900803493189845008) (lf 1099008059235991656) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 7379535397975390371892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 990896933328093234) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 882803388063301668) (lf 3195205) (lf 3195205))) (node (node (lf 56628540203047) (lf 1135017065582231568) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 1116994970222854202) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461493) (lf 111063493050442) (lf 139104664461493) (lf 139104664461493)) (node (lf 3375481) (lf 6979780646) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 9002812842170206535722) (lf 77978150488493595035746308)) (node (lf 1941693) (lf 7600761203478323494936) (lf 1941693) (lf 1941693)) (node (lf 133605092909203) (lf 963883575726948416) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 1062968266563772504) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930122) (lf 1134996726765027356) (lf 1098987168514752568) (lf 1206980094371930122)) (node (lf 31339772796951) (lf 810733698323693596) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564270233) (lf 860280996711710732) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345000124) (lf 8707745985290935238668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642899) (lf 927851485340483656) (lf 9002956971651933814852) (lf 14429642899)) (node (lf 139100906021045) (lf 963870381587218478) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925315) (lf 12818645028) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 7748515297854340235284) (lf 3178789) (lf 3178789))) (node (node (lf 8117414155484147122316) (lf 102258474074128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047028807) (lf 9150512901047276126260) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 134153237332024) (lf 16980484325) (lf 16980484325)) (node (lf 3260753) (lf 891816085010481188) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 109962102112272) (lf 9002956957358282653738) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 6715425574329711493144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241853509) (lf 927851481917931592) (lf 6241853509) (lf 6241853509)) (node (lf 113643749955257345633878072) (lf 666609714423037964) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1224996691971784716) (lf 837768497676632116) (lf 120953259130936) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 7896017197248293535772) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820175514) (lf 990868890211549196) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056439) (lf 945837291111481364) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 981902377450422358) (lf 972886378143219782) (lf 14563877015)) (node (lf 11806208975238779568160) (lf 7516717102) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 118760074313766) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 945837292588253204) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 98963563118608) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 9150422830154240180278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 909834889686761540) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 945864778902454308) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1237127) (lf 89620398735384) (lf 846774593460338738) (lf 1237127)) (node (lf 33538930286643) (lf 9297978751853001097240) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 9298122896727891165262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 1098955282677268492) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 8707755018878469062716) (lf 14161436819)) (node (lf 67623924883483) (lf 9150422815860589019164) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353181) (lf 891794096455729172) (lf 16980353181) (lf 16980353181)) (node (lf 2105593) (lf 765693307493105684) (lf 2105593) (lf 2105593))) (node (node (lf 14698111123) (lf 136350381572208) (lf 9002984000946279481426) (lf 14698111123)) (node (lf 15369576645) (lf 1117012562409111598) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 105014769811498) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473723) (lf 6979633188) (lf 3473723) (lf 3473723))) (node (node (lf 303139) (lf 1135009369000722448) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 927841586313281590) (lf 15906414733) (lf 15906414733)) (node (lf 8389599349) (lf 945864779774967878) (lf 8389599349) (lf 8389599349)) (node (lf 3228009) (lf 120953259130916) (lf 3228009) (lf 3228009)))) (node (node (node (lf 5033517067) (lf 819744752848519196) (lf 990895278289027128) (lf 5033517067)) (node (lf 33538661720085) (lf 900803495874592792) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 105013293342740) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 1098955282677432332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 702645114753925252) (lf 1116994973108994106) (lf 1098981670956892220) (lf 702645114753925252)) (node (lf 1548349) (lf 8043708243428550230044) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 105015977410596) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 972858889278521364) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 83570400100368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 900818886352961588) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 1062947375842844722) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 972875381952888868) (lf 3342661) (lf 3342661))) (node (node (lf 10847144912192639614982) (lf 981902372551442448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130855776862350) (lf 9150485882748046737466) (lf 130855776862350) (lf 130855776862350)) (node (lf 1117027414004498612) (lf 1098989367538212938) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3506553) (lf 972880879511109670) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 10939293760) (lf 990885382684344362) (lf 1335429)) (node (lf 61026049810471) (lf 9297861658262689251352) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 1135020364117164096) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 120953259155548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1155211) (lf 102265520603182) (lf 111057654333496) (lf 1155211)) (node (lf 30239992635415) (lf 900805692213280796) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 860290892316508172) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 9002956940865608237068) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 981894683016511560) (lf 9002983993249698086980) (lf 7896026202252887867526)) (node (lf 12685058205) (lf 1135007169977434158) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 134153237332004) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8707745989688981749780) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 117653515911184) (lf 778273) (lf 778273)) (node (lf 57730333745221) (lf 9150548929844295155764) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211023) (lf 909832140706365500) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 990895278289027108) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 119857706909712) (lf 9003074050948594499626) (lf 4630683653)) (node (lf 102816485367955) (lf 7896017195049270280216) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973254165) (lf 963880278936961096) (lf 5973254165) (lf 5973254165)) (node (lf 140754200477940) (lf 7969660049559096819724) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570207763) (lf 963877534721294388) (lf 134148204068920) (lf 5570207763)) (node (lf 66524279119897) (lf 9297969746852769595420) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869853) (lf 1062926485121916940) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 1062930883167944724) (lf 2023615) (lf 2023615))) (node (node (lf 972865490711134356) (lf 1117010366271782998) (lf 9003074066341757288518) (lf 972865490711134356)) (node (lf 11806492703664705568800) (lf 963880277192015918) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 129749620613158) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 972858890352525332) (lf 3227955) (lf 3227955))) (node (node (lf 855771900466610318) (lf 900819985864507408) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15772377291) (lf 963870381587300406) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 972885284470063172) (lf 7718199347) (lf 7718199347)) (node (lf 3473755) (lf 1098987168514752548) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253511) (lf 927848735823216664) (lf 9002893911361545863218) (lf 1253511)) (node (lf 33538661834789) (lf 9150422813661565763608) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 1117005965339525198) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 765688909446594572) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946361877) (lf 100066497790006) (lf 8117477222917199183932) (lf 1946361877)) (node (lf 94905178124557991190806554) (lf 963856087936139292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248788697) (lf 972882532805312532) (lf 17248788697) (lf 17248788697)) (node (lf 3227907) (lf 7231925398996240449556) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 1135043456478969976) (lf 9003074072938827055186) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1135043453861691438) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 97862910672946) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 846770192460890148) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 119852807749648) (lf 1400995) (lf 1400995)) (node (lf 129755929673868) (lf 981884781841825846) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389566517) (lf 108858631249990) (lf 8389566517) (lf 8389566517)) (node (lf 3178861) (lf 134148204068900) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13624254603) (lf 107212853215260) (lf 891820483057057848) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 8043708241229526974488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901705) (lf 105015977697340) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 7748479264659274694668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 810733705035423876) (lf 113260637044800) (lf 8117459212916736180292) (lf 810733705035423876)) (node (lf 33539064504349) (lf 8043744272225569259548) (lf 33539064504349) (lf 33539064504349)) (node (lf 942115) (lf 107758515421220) (lf 942115) (lf 942115)) (node (lf 3424537) (lf 1098959680723943444) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186389) (lf 810733698323546128) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 98963563216948) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 105015977410616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260743) (lf 1098976173398310948) (lf 3260743) (lf 3260743))) (node (node (lf 10994520702000933650442) (lf 119854284357648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583899665) (lf 8043744288718243676218) (lf 7583899665) (lf 7583899665)) (node (lf 8121147479) (lf 990907373118521426) (lf 8121147479) (lf 8121147479)) (node (lf 3375485) (lf 945863679390810150) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 1098987168514752550) (lf 155653)) (node (lf 1053944578863022218) (lf 1135043453861691408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5839151123) (lf 9298276008120105762874) (lf 5839151123) (lf 5839151123)) (node (lf 16712130803) (lf 1098993770618060882) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 963859940924637212) (lf 107759119401016) (lf 13624500363)) (node (lf 103366241173652) (lf 9150548914451132366872) (lf 103366241173652) (lf 103366241173652)) (node (lf 14564384969) (lf 12818645087) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719069) (lf 9002857861673805905932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838659591) (lf 119859854393408) (lf 7969903274725300846660) (lf 5838659591)) (node (lf 68723839311901) (lf 819754091852234798) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 115461539381284) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7969840197942238478356) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 963856087935844368) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 8043681235024925491252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 115461539381304) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 115454224302116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 89620666875920) (lf 7453367404769078444074) (lf 1597575)) (node (lf 32439284441139) (lf 900803493190025240) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973368853) (lf 1117012562409111616) (lf 5973368853) (lf 5973368853)) (node (lf 70926621024313) (lf 129749620686943) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3154255887) (lf 117658683621422) (lf 115455700910136) (lf 3154255887)) (node (lf 135252682399922) (lf 1116978477548290076) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 9003074034455920082956) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 963883580894396494) (lf 9003074065242245660740) (lf 10330428900450345598996)) (node (lf 532543) (lf 102262098051118) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 105015977410598) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 9002902902068126203924) (lf 3326247) (lf 3326247))) (node (node (lf 86441664369572614215221262) (lf 819754091852234768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 1116991671688364084) (lf 14564270277) (lf 14564270277)) (node (lf 131407344877774) (lf 990895278490615868) (lf 131407344877774) (lf 131407344877774)) (node (lf 3391829) (lf 909834881834975268) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 138549404860432) (lf 97863514652722) (lf 10000375941)) (node (lf 133603213598867) (lf 6863008534118911098904) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852302357) (lf 9298140907827865796680) (lf 7852302357) (lf 7852302357)) (node (lf 2056315) (lf 76969572335628) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1135006073083625524) (lf 8117450201319434911804) (lf 10403094675)) (node (lf 11511308769138242387992) (lf 819740901605031964) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16980353243) (lf 105013292875796) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 945837291111497748) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644171) (lf 119857707090010) (lf 9002983996548232970314) (lf 3959644171)) (node (lf 680003) (lf 1117005965339246638) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 860290894329774122) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 1098959680724336660) (lf 3359031) (lf 3359031))) (node (node (lf 2214797329) (lf 1116992771199516688) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 7600959378354602573878) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 107764958167108) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 990907372917112868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109961364422788) (lf 89620399128600) (lf 1098976173398753330) (lf 109961364422788)) (node (lf 64324987412501) (lf 981868287690801176) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004270019068102) (lf 9298140915524447191126) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 70926889558077) (lf 891789696731381772) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 99516071190675) (lf 107214866481210) (lf 8707809062073997606972) (lf 99516071190675)) (node (lf 138001260109979) (lf 7600959364060951412764) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752254075040) (lf 1062930883168428052) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326211) (lf 8707664924895688933396) (lf 3326211) (lf 3326211))) (node (node (lf 51129505521677) (lf 819738698689216528) (lf 9003074076237361938520) (lf 51129505521677)) (node (lf 47833655336967) (lf 9150404814656219037748) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255266859) (lf 891817741525762098) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 1098971775351734308) (lf 3522881) (lf 3522881))) (node (node (lf 10773348927598900822020) (lf 981894675969933328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532717255) (lf 927843783054721082) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 972888583004946506) (lf 139104933028069) (lf 139104933028069)) (node (lf 3482023) (lf 107756703383590) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 1099008059235991590) (lf 548871)) (node (lf 12684976269) (lf 6862891440528599253016) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222074355730) (lf 109958679560256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 118760074444888) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559941) (lf 89620667564060) (lf 990900775847247928) (lf 15944059559941)) (node (lf 134153036538004) (lf 1116976278525575192) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311441666201) (lf 105012755988492) (lf 119311441666201) (lf 119311441666201)) (node (lf 139104664395965) (lf 7969876222341210996748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12282175639) (lf 136352529055808) (lf 8117513256112264724548) (lf 12282175639)) (node (lf 11658900734477227950108) (lf 1135006070465789998) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892547) (lf 120959097602084) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 9002857866071852417044) (lf 3473695) (lf 3473695))) (node (node (lf 8117288054694580748428) (lf 1134992876326060048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166964805) (lf 7896134304032744914996) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868452) (lf 12818645048) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178833) (lf 129749620293668) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 102265520603152) (lf 8707755008982864412714) (lf 1597587)) (node (lf 92484965266054652776169490) (lf 83570400280600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852417093) (lf 1135043453861691456) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955258445950812216) (lf 1099008059235991647) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706439) (lf 138549404860462) (lf 118754235842616) (lf 13892706439)) (node (lf 31339772813337) (lf 810733699129049116) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820241098) (lf 972882532268441612) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105591) (lf 846758097832935444) (lf 2105591) (lf 2105591))) (node (node (lf 10330573028833030774806) (lf 1117005968225271886) (lf 8117513257211776352326) (lf 10330573028833030774806)) (node (lf 1564859) (lf 113254932676654) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 108864469516326) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 9002920916466635718676) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 927840484519739408) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 7379535399074901999670) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 1098983325056270396) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424599) (lf 107759119400996) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617434119) (lf 819744752580083736) (lf 7748479285549995622450) (lf 2617434119)) (node (lf 8929061900174174208146) (lf 8043600154838469885976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106488855) (lf 8043744299713359953998) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 972854491231846412) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 100066497396790) (lf 7748524327043827548220) (lf 14161207443)) (node (lf 33539064422427) (lf 7379535384781250838556) (lf 33539064422427) (lf 33539064422427)) (node (lf 2072797) (lf 846758100181942292) (lf 2072797) (lf 2072797)) (node (lf 8657969217) (lf 6936741465019331723284) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 8117540285406610391122) (lf 12550643867)) (node (lf 1728707) (lf 1117010363385823278) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 945860936517435434) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 103358119854116) (lf 3359035) (lf 3359035))) (node (node (lf 1319069) (lf 927843783054671888) (lf 1319069) (lf 1319069)) (node (lf 14832722061) (lf 9150485880549023481910) (lf 14832722061) (lf 14832722061)) (node (lf 16309182643) (lf 1098986074036666436) (lf 16309182643) (lf 16309182643)) (node (lf 3342691) (lf 118754235842596) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885787659) (lf 89620667023388) (lf 909830483788398648) (lf 2885787659)) (node (lf 31339638464533) (lf 7600959361861928157208) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 1135026961187209306) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329235005) (lf 990868890009927692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516071190661) (lf 981886984287633466) (lf 9002983988851651575868) (lf 99516071190661)) (node (lf 9224227824150620029082) (lf 9150485866255372320796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 105014769303588) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 891794094777892884) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 927825091356721168) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 837768494254080052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 105015306682418) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 891810587452260388) (lf 3227973) (lf 3227973))) (node (node (lf 56628003266567) (lf 963883575726948368) (lf 56628003266567) (lf 56628003266567)) (node (lf 130855776895174) (lf 1135009369000771642) (lf 130855776895174) (lf 130855776895174)) (node (lf 1135043461982863588) (lf 111057654505546) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408249) (lf 129749620293670) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 89620398759960) (lf 846770192461004842) (lf 1106053)) (node (lf 1941645) (lf 8043483061248158040088) (lf 1941645) (lf 1941645)) (node (lf 1089990970954113218) (lf 981897974504865856) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 1098997064119550015) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094170578948) (lf 1135014318951071772) (lf 945866977925742648) (lf 1206980094170578948)) (node (lf 65424767508531) (lf 819740897712652316) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711884953) (lf 765688908842614796) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513899808129212) (lf 9002893890470824935436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 8117540277710028996676) (lf 12282159239)) (node (lf 12685107357) (lf 981884780365135918) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 6980100132) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 7969876226739257507860) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615890572) (lf 4295344144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745223) (lf 9298086853637220974644) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941733) (lf 134148203995192) (lf 1941733) (lf 1941733)) (node (lf 3293521) (lf 909830483788398628) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483134469) (lf 113260637044752) (lf 972870984980430890) (lf 2483134469)) (node (lf 102816619602099) (lf 810731500105793560) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852499033) (lf 9150512912042392404040) (lf 7852499033) (lf 7852499033)) (node (lf 136905775554777) (lf 6936642381429482881036) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 98966985769012) (lf 1062970465587003448) (lf 1204243)) (node (lf 66524279136281) (lf 8043591149838238384156) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020317460381850) (lf 105012756545548) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 972858889278357524) (lf 2056431) (lf 2056431))) (node (node (lf 10805780629) (lf 981902379597906006) (lf 9002983994349209714758) (lf 10805780629)) (node (lf 11806492703664705601592) (lf 136347495432238) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 120959097602086) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 8707809040083765051412) (lf 3522863) (lf 3522863))) (node (node (lf 1237135) (lf 1116991671687872528) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 9297996782744185028662) (lf 14698537163) (lf 14698537163)) (node (lf 7852679219) (lf 909834883244310596) (lf 7852679219) (lf 7852679219)) (node (lf 3359067) (lf 972886377069330468) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 107212584779800) (lf 8707709977384637136946) (lf 1630343)) (node (lf 31339638579237) (lf 837753097870065688) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215052822) (lf 981897975981359182) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 846753699786440716) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 927848737836482614) (lf 9002902924058358759484) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 9297996768450533867548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 9002776801278559600660) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 136352529055856) (lf 990907373722501202) (lf 12550627467)) (node (lf 13490495621) (lf 1135026961187029038) (lf 13490495621) (lf 13490495621)) (node (lf 13282196222757368004680) (lf 93465468461098) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506491) (lf 129749620146212) (lf 3506491) (lf 3506491))) (node (node (lf 319523) (lf 109955995140112) (lf 319523) (lf 319523)) (node (lf 15906611341) (lf 9150512902146787754038) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867061) (lf 972886377539240006) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260777) (lf 1062970465587003428) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597722763) (lf 878301993364799516) (lf 103361072824376) (lf 9597722763)) (node (lf 64325524299813) (lf 9150485864056349065240) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401625) (lf 12818571302) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 7231970430594467725324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733705035423890) (lf 1135009371618508858) (lf 9003074060844199149628) (lf 810733705035423890)) (node (lf 35738222026805) (lf 927827292662120476) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 103360468844580) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 990873288056438804) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663780156267462668) (lf 1116976278524854288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023060679) (lf 927840484519837748) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1098976173398417458) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 990889780730806308) (lf 3162439) (lf 3162439))) (node (node (lf 1400875) (lf 117655261069328) (lf 1400875) (lf 1400875)) (node (lf 7583948873) (lf 9298059835337991585850) (lf 7583948873) (lf 7583948873)) (node (lf 1135041812513980596) (lf 972892981051457618) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3539321) (lf 990895278289027110) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 119857706909763) (lf 93465468141610) (lf 1597573)) (node (lf 11142328850567594852390) (lf 810731499300438040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 981902372551442496) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 1062970465587028060) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537246853) (lf 10939269166) (lf 1062960569982206008) (lf 10537246853)) (node (lf 65424633258023) (lf 927827290380156956) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978131) (lf 882810539720867852) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056887) (lf 972854492306014220) (lf 1056887) (lf 1056887))) (node (node (lf 1253401) (lf 109962102440008) (lf 990899677141106756) (lf 1253401)) (node (lf 16980091061) (lf 102258876825646) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 134148203995172) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 9002893894868871446548) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 119852807602192) (lf 221207) (lf 221207)) (node (lf 7047159881) (lf 9298122882434240004148) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 909830485197799484) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 103361072824356) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 119859854393360) (lf 846774590507515954) (lf 4630814725)) (node (lf 133603213615283) (lf 8043591147639215128600) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852466197) (lf 9150548940839411433544) (lf 7852466197) (lf 7852466197)) (node (lf 1153058410315284696) (lf 9002677717688710758412) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422740499) (lf 981883685752750132) (lf 1099008059235991608) (lf 3422740499)) (node (lf 66524816023577) (lf 6863008536317934354460) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1098983321835044876) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 1098959680723779604) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1117010368419266646) (lf 7969939306820854759498) (lf 1269787)) (node (lf 1597507) (lf 981894675969933358) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 134153237332006) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 8707836061681529323540) (lf 3277107) (lf 3277107))) (node (node (lf 1318945) (lf 927841584031383568) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 981884780365217846) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 972885278027612228) (lf 16577896691) (lf 16577896691)) (node (lf 3490139) (lf 972888576092618788) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646727) (lf 963859940656201752) (lf 9002902918560800620594) (lf 1646727)) (node (lf 33538661834773) (lf 9297996766251510611992) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415303) (lf 1135020364117442638) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 801717703244398604) (lf 16846250171) (lf 16846250171))) (node (node (lf 3556974613) (lf 1116992774085738550) (lf 909830485801779260) (lf 3556974613)) (node (lf 103916399648939) (lf 981870486714056732) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832836769) (lf 972858889748545556) (lf 14832836769) (lf 14832836769)) (node (lf 3252619) (lf 7305712375291212873748) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1135043458626453624) (lf 990910672257384536) (lf 1286173)) (node (lf 47834058006599) (lf 6863008549512073887796) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 860290894866645042) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 882798990016725028) (lf 3375425) (lf 3375425))) (node (node (lf 1466531) (lf 7516717072) (lf 1466531) (lf 1466531)) (node (lf 129757137682572) (lf 1116992771199991862) (lf 129757137682572) (lf 129757137682572)) (node (lf 112434676557187077582389300) (lf 1062958370959122502) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3195245) (lf 1099008059235991588) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11476787339) (lf 900809546141335580) (lf 909834881834975288) (lf 11476787339)) (node (lf 103915996995733) (lf 927825093638864920) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973286937) (lf 107764958093380) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245805) (lf 7969840193544191967244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 113262784528448) (lf 891820485338775620) (lf 1237015)) (node (lf 68723570860085) (lf 981870488190664732) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 108864469516324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 7231970434992514236436) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230805) (lf 837755296490422288) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486173319) (lf 1116991671687970868) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 103360468844600) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 103358120001572) (lf 3293511) (lf 3293511))) (node (node (lf 10994736874783047434250) (lf 1117012562409111568) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 184725470298184) (lf 963872582355566650) (lf 184725470298184) (lf 184725470298184)) (node (lf 8121147447) (lf 115461539561554) (lf 8121147447) (lf 8121147447)) (node (lf 3391869) (lf 972885277557686310) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 1098993765584617510) (lf 548869)) (node (lf 1548459) (lf 702645107840745496) (lf 1548459) (lf 1548459)) (node (lf 7718264915) (lf 927851479636181056) (lf 7718264915) (lf 7718264915)) (node (lf 16712130791) (lf 1098993765584724050) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 1062957271447273528) (lf 7453250302387237781643)) (node (lf 134153036538034) (lf 9298122867041077215256) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711885015) (lf 129755190755423) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719037) (lf 7305793435686459179020) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838921751) (lf 10939662400) (lf 8117477227315245695044) (lf 5838921751)) (node (lf 68723570810909) (lf 98960341893166) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 115455096930340) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 8117414150532183326740) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 981870486713761808) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 900818889037381684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 115455096930360) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260747) (lf 118753161838628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 10939121680) (lf 7969876238833885413418) (lf 1204363)) (node (lf 32439150206995) (lf 927825091356901400) (lf 32439150206995) (lf 32439150206995)) (node (lf 6241804357) (lf 1135026961187029056) (lf 6241804357) (lf 6241804357)) (node (lf 66527500640313) (lf 134153237332072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301739535) (lf 119857706909742) (lf 1062964968028782648) (lf 5301739535)) (node (lf 1107989974220161174) (lf 1134992876326207516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439131) (lf 909804096918732812) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 81366410887188) (lf 974943) (lf 974943))) (node (node (lf 10330573015638421454868) (lf 963883583041880142) (lf 7748542346939895201862) (lf 10330573015638421454868)) (node (lf 516155) (lf 1116994970222805038) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 103360468844582) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 7748542319452104507412) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 837768490630152208) (lf 1319067) (lf 1319067)) (node (lf 118760746303684) (lf 1135006070466281524) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856946281) (lf 105015977771068) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424597) (lf 945863679390810148) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 138551552344080) (lf 1062947375842525234) (lf 13221601413)) (node (lf 6863008549520194945170) (lf 819738699360550936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711205908) (lf 1117002666804641864) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389615707) (lf 846753699786424332) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1135006070465912884) (lf 882808888037507132) (lf 12013707411)) (node (lf 1531963) (lf 9150404801462079504412) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 860285395295158292) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 972858889278373908) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 119854284357699) (lf 9003002010946742485066) (lf 6107389979)) (node (lf 1614019) (lf 1135020364117164078) (lf 1614019) (lf 1614019)) (node (lf 135255904018630) (lf 882810541734133802) (lf 135255904018630) (lf 135255904018630)) (node (lf 3424567) (lf 9003074038853966594068) (lf 3424567) (lf 3424567))) (node (node (lf 4362346521) (lf 1135007169977434128) (lf 4362346521) (lf 4362346521)) (node (lf 15906463941) (lf 7896107283534492270646) (lf 15906463941) (lf 15906463941)) (node (lf 16577880243) (lf 107759119622212) (lf 16577880243) (lf 16577880243)) (node (lf 3514795) (lf 115455700910116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 1116982327987077144) (lf 9003074055346641010738) (lf 1138699)) (node (lf 33538930286629) (lf 83570400428056) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 1117010363386036310) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 70926889492541) (lf 909804095509299212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99516339626131) (lf 900827140340645946) (lf 9002956967253887303740) (lf 99516339626131)) (node (lf 138001260044443) (lf 7896107269240841109532) (lf 138001260044443) (lf 138001260044443)) (node (lf 17181671584) (lf 1098983322371915796) (lf 17181671584) (lf 17181671584)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 837753097467133968) (lf 1098999263142936668) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 9297978767246163886132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 97860293378084) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 109958679560208) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813078204559) (lf 981886979388473402) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 972888576562495562) (lf 139104933028021) (lf 139104933028021)) (node (lf 3277173) (lf 118753161838630) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 801734195918815274) (lf 155659)) (node (lf 15906201741) (lf 702645109048705048) (lf 15906201741) (lf 15906201741)) (node (lf 133605361377491) (lf 1117002666804314176) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 118754235899992) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 1116982328255512604) (lf 108858631045176) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1134990677303492632) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 76972189581324) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445872513900345131228) (lf 8117450174931155845132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429659287) (lf 138549404860480) (lf 945863680867319876) (lf 14429659287)) (node (lf 12685107381) (lf 100059853537326) (lf 12685107381) (lf 12685107381)) (node (lf 1892515) (lf 120952655151140) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 7305793440084505690132) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939732) (lf 98959536537616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259987013) (lf 8043708256622689763380) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 6980100152) (lf 16980484331) (lf 16980484331)) (node (lf 3211601) (lf 134148203675684) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 10939269136) (lf 909820590197129258) (lf 7158066364012550996100)) (node (lf 92487031319406406334308386) (lf 1116976278525034520) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5570600981) (lf 7896134315027861192776) (lf 5570600981) (lf 5570600981)) (node (lf 113643491687329514818043960) (lf 666609713080860684) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 113259295359110) (lf 138551552344110) (lf 1062968266563715128) (lf 113259295359110)) (node (lf 66524279136309) (lf 7379508363183486566428) (lf 66524279136309) (lf 66524279136309)) (node (lf 990912328639266970) (lf 972854491702034444) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105583) (lf 882786895388770324) (lf 2105583) (lf 2105583))) (node (node (lf 10330573028833030774804) (lf 1135020366734786638) (lf 9002956972751445442630) (lf 10330573028833030774804)) (node (lf 1564855) (lf 117653516058670) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 111063492804646) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 7969939277134040809492) (lf 3408175) (lf 3408175))) (node (node (lf 1269911) (lf 963869282075574288) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 8043618185729653817398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194665) (lf 891820491177246788) (lf 7584194665) (lf 7584194665)) (node (lf 3490135) (lf 1062957271447273508) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 837759151089598488) (lf 7969840214434912895026) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 819738702581776408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426780905495) (lf 963883577471844430) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599027) (lf 76972793561100) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 107214598045750) (lf 7969885255928744820796) (lf 12013756563)) (node (lf 32439015923739) (lf 7600896313666168111132) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810589) (lf 882810540257738772) (lf 1810589) (lf 1810589)) (node (lf 17249050873) (lf 7231889370199221420052) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 972892975212986450) (lf 14698127515)) (node (lf 1613893) (lf 1135024762163740718) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 972882534281707562) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391803) (lf 107756703236132) (lf 3391803) (lf 3391803))) (node (node (lf 1319065) (lf 102262098051088) (lf 1319065) (lf 1319065)) (node (lf 15906611397) (lf 9298059833138968330294) (lf 15906611397) (lf 15906611397)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157)) (node (lf 3178857) (lf 1062968266563715108) (lf 3178857) (lf 3178857)))) (node (node (node (lf 5033271307) (lf 810737553593761820) (lf 945859281344233528) (lf 5033271307)) (node (lf 64325255864357) (lf 7896107267041817853976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 9298276025712291807322) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 76972793724940) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339626117) (lf 981891933633462330) (lf 990895279094595644) (lf 99516339626117)) (node (lf 9224227824150619963546) (lf 9298059818845317169180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 105015306240036) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 909808493555810324) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 963853888912556048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768159698950) (lf 9150422829054728552500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 97863514972210) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 909824986230177828) (lf 3260741) (lf 3260741))) (node (node (lf 10847144912193109418018) (lf 1117005965339246608) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113813011087502) (lf 8043681238323460374586) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298276040563618513076) (lf 1062960569982378058) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3424633) (lf 882808885621522470) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 89620667195420) (lf 882798990016839722) (lf 1138821)) (node (lf 129754989936780) (lf 702645112269930520) (lf 129754989936780) (lf 129754989936780)) (node (lf 981902380672499858) (lf 113257214492736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 1098997069152944216) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206980094371930116) (lf 98966985670702) (lf 972888576092618808) (lf 1206980094371930116)) (node (lf 31339772698647) (lf 837755296490569756) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 860285394758287372) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9335178535360133824700) (lf 8707754992490189996044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 972885278631592004) (lf 14429642887)) (node (lf 16980091067) (lf 100063074762798) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 129755190755364) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 8117450179329202356244) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 109955994992656) (lf 270363) (lf 270363)) (node (lf 5973286981) (lf 8043744285419708792884) (lf 5973286981) (lf 5973286981)) (node (lf 2072813) (lf 882810542942093372) (lf 2072813) (lf 2072813)) (node (lf 3342673) (lf 945859281344233508) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 117658683621392) (lf 1062942977796407338) (lf 4630618117)) (node (lf 100617462112403) (lf 7379508360984463310872) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241853461) (lf 9298086864632337252424) (lf 6241853461) (lf 6241853461)) (node (lf 141303956283609) (lf 7231790286609372577804) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1543675923) (lf 900827139937992756) (lf 1098999263142838328) (lf 1543675923)) (node (lf 35737953542169) (lf 810733702350274588) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 76972794044428) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 990873288056274964) (lf 2056383) (lf 2056383))) (node (node (lf 14563877013) (lf 117658683834454) (lf 9003002008747719229510) (lf 14563877013)) (node (lf 96718788228421268288241696) (lf 138546787123246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134156258156740) (lf 12818645030) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162419) (lf 9002956945263654748180) (lf 3162419) (lf 3162419))) (node (node (lf 1564823) (lf 1135006070465789968) (lf 1564823) (lf 1564823)) (node (lf 15772278987) (lf 900819985864589366) (lf 15772278987) (lf 15772278987)) (node (lf 7986896947) (lf 945863686705791044) (lf 7986896947) (lf 7986896947)) (node (lf 3391835) (lf 108858631045156) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 9002857882564526833714) (lf 13355835527)) (node (lf 31339638579221) (lf 7379535382582227583000) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 9150566958536455831630) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 765688906225369100) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 963870386754863158) (lf 7748542341442337062972) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 900805692213428252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 945860935041040404) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 801722101290909716) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 138549404860528) (lf 9003002015344788996178) (lf 14698111115)) (node (lf 15369543813) (lf 136347495825454) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044872) (lf 1098983323848310826) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522875) (lf 801734195516096548) (lf 3522875) (lf 3522875))) (node (node (lf 352291) (lf 113254932676624) (lf 352291) (lf 352291)) (node (lf 129757137682628) (lf 8043744286519220420662) (lf 129757137682628) (lf 129757137682628)) (node (lf 8121131061) (lf 990900776048754758) (lf 8121131061) (lf 8121131061)) (node (lf 3309929) (lf 1098999263142838308) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10403029131) (lf 837759151358033948) (lf 1062952873400696888) (lf 10403029131)) (node (lf 64325524299797) (lf 9298059816646293913624) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882121) (lf 105015306608690) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672121417788) (lf 7305757406889440149516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 810731505810817156) (lf 1135014320964337722) (lf 7748524331441874059332) (lf 810731505810817156)) (node (lf 35738222026781) (lf 9150512887853136592924) (lf 35738222026781) (lf 35738222026781)) (node (lf 876611) (lf 107756703440932) (lf 876611) (lf 876611)) (node (lf 3375385) (lf 81370840236052) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736230924) (lf 1134990677302771728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118210990497927) (lf 963869282075672628) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 1098983324385181746) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 97863514603556) (lf 3211591) (lf 3211591))) (node (node (lf 32438747488267) (lf 1117010363385823248) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302198289) (lf 927843785336537146) (lf 5302198289) (lf 5302198289)) (node (lf 1135043461982748852) (lf 972892974609006674) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3187075) (lf 103361072824358) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 10939662403) (lf 1062942977796014122) (lf 1138823)) (node (lf 11142328850567594852366) (lf 819738698689396760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241853523) (lf 117655261069376) (lf 6241853523) (lf 6241853523)) (node (lf 66528306077785) (lf 1098999268176199772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537246853) (lf 13086752814) (lf 1098989367538040888) (lf 10537246853)) (node (lf 65424633159703) (lf 963856087935991836) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 9002983962463372509196) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301653) (lf 1117002671837872200) (lf 9003002007648207601732) (lf 31337759301653)) (node (lf 16980091037) (lf 900822184887795758) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 105014769303590) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 7748524305053594992660) (lf 3162407) (lf 3162407))) (node (node (lf 516123) (lf 7516569616) (lf 516123) (lf 516123)) (node (lf 119310502125765) (lf 981883682330198068) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449731119) (lf 945860937725395004) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 1062952873400696868) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1155205) (lf 10939662352) (lf 882803388063350834) (lf 1155205)) (node (lf 133602810945683) (lf 810731503327019032) (lf 133602810945683) (lf 133602810945683)) (node (lf 7852499013) (lf 9298122893429356281928) (lf 7852499013) (lf 7852499013)) (node (lf 136905708437720) (lf 76968364376076) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570256915) (lf 981891933230809140) (lf 7305793462074738245692) (lf 5570256915)) (node (lf 11511056563710617616408) (lf 819740898383806492) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389369885) (lf 1098955282677751820) (lf 8389369885) (lf 8389369885)) (node (lf 1153058960071049406) (lf 81367618863124) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3959660571) (lf 1135024764781297750) (lf 8117513259410799607882) (lf 3959660571)) (node (lf 565315) (lf 1117002666804314158) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 134148203995174) (lf 7986798631) (lf 7986798631)) (node (lf 3326259) (lf 9002983966861419020308) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 963870381587218448) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 100063074844726) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 990899682979577924) (lf 16846332147) (lf 16846332147)) (node (lf 3539291) (lf 111057654333476) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 963877532842246168) (lf 9002920932959310135346) (lf 1253509)) (node (lf 64325524299827) (lf 900803493190172696) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441649815) (lf 9298276019115222040654) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 9002812825677532119052) (lf 16846119099) (lf 16846119099))) (node (node (lf 3557007381) (lf 1135007172595253302) (lf 9002920938456868274236) (lf 3557007381)) (node (lf 138001394393267) (lf 85769423683612) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248788641) (lf 990873288258060308) (lf 17248788641) (lf 17248788641)) (node (lf 3285391) (lf 7748434233061047418900) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 702645106632753168) (lf 9003002018643323879512) (lf 33537051025421)) (node (lf 56630151028807) (lf 819754092523339828) (lf 56630151028807) (lf 56630151028807)) (node (lf 8255283307) (lf 846774592856358962) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 972870983906312228) (lf 3408193) (lf 3408193))) (node (node (lf 1315079680977813508) (lf 136347495432208) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 129757137633420) (lf 1135007169977909302) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104933028083) (lf 1098987173548294214) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244397) (lf 846774590507466790) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624270987) (lf 900827138327379996) (lf 945863679390810168) (lf 13624270987)) (node (lf 134702859460787) (lf 9150512885654113337368) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901657) (lf 115461539487826) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 8117414146134136815628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 117658683621440) (lf 8707755023276515573828) (lf 3691192343)) (node (lf 68723570860061) (lf 1116978477548830748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 108858027065380) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 7305757411287486660628) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 85766202163216) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 1135006070465888308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 107764957872184) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 107756703383588) (lf 3342663) (lf 3342663))) (node (node (lf 10994736881380117200906) (lf 1135026961187029008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 981886980865081402) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 115455701016658) (lf 7986896951) (lf 7986896951)) (node (lf 3416479) (lf 107759119400998) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p34152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485e7a1911f085e455a90ac6ad0d661a3a20cc5cd08310dd6308837508d5401e7649007085e400a873cf0d21ce10bc8655213839e124c09d441981a61062908c34b0af21462907c493039e1b4427242ed865a0bb2906c0c9083508c60ec8230a4170d340648418a41319541765207a40e3acc2138eb6a40f11042178fc4a40b0d3420c5203a2020f8c8845201814a08828ffc53f0b6e0a7427e81f30dce1f32177c32d05dd47f60a68190a3f71b0c2ea8674a3f314842aa4b6583ae01b40ff4a3394a228cc8fc8b5f057a2d928fcc2b1056a2df2519ca51148228cc1598a34a3ef1acc3558640a3eb1b1433a51f3821e11a2395c3430ace1cac8f751f1865a16fc2e182eaa3df075c03981fe8ee31f143b846f58f8a1bd28f6c68d0be147ae0e686ab23d3133c27351e78a12142c33051e58a02140c33051e381be05c28f0c59d0656029410f51df8d8e0cda8eec33f0a4e0d428edc5250cd6162a8ecc5290ac6075c03691d503fa467c38951d78c9e1b3c35f51cb80e607f239bc7f70e6d47268e4852d0a5244928e4cfaf0a4a3ec28e2c0d308390a8619482a0a37b1d74396c8090e591c0e3ff87028c9f19443278518a37715c42d251b1828212827f3c64d028e0b5a393c5cd01a6092a0cac5bd0a32181c2f941938326069c0ca471f89fa472c2c541e58a460792321c541009e0db2014c029215918fe32186ad0c7d1b8e8b885890daf1f7c38b44fb8f52202437b41e38cd2162a014d1bd2162141c282850309fe36240f1801f004e019c01484f309ea13ec2d985b52142410437190811f0e46c484b808500f64064735803523761c4c36b871f0e4e07fc1638fe7049e0a3c0f9804f21160e841c2846308c20aa28d8c1e30dc6420429990af237a42c401485b3214213e427a8067004e146c2828503083612642d783b12322161a371c34f0dc646f429b4029805242bc371c51b237a42c40f18533210246cc8d887710dc61c6c7c391c922e100a60148f86a3630cfc1a880371cd601dc8d840298afa078c8de851b03a614dc8e283430ac200a41d0908b0b5e14ec2c391d189fa472e3ed87f70f9100a62b08028a38b425c7f381e300f639ac01a80852032158c2be91bd0a6e074c00f851b0a0a13fc29e91710e261b5c3e484fd0682422c1d083b90705078e8de90b10a36141c28281e31f0e074c8e590810a66010c857802f23a23bcc01c91d71fce14f48e287130dae1f2422190ab23b20d0c2b084fca3b30f1484b51d78b6616d485080d3208147460f185070a0a46f48588f8723a2472c8408043005e02d40e9851b0a02031c82085b503c21c4c36b873704660b1c8eb82052031475e7c381d3237a42c40f185070a0a47448e59081008600bc06390410b6a146c29990af03c21c4c36b80c921421f241a2856309fa14f47f341e183a607828eac1d3006a079a8e9c5610b0d4746283850504f2098c77990410082031c01751cba37a42c48e58041088a3bca8e5c1e3237a42c42838505239600ba8e7c1d3239b09d40f351cb888a3bcc21680c921411b662b1858683c7078c7c380351cd61b641089070a39314cc7c3803d21011b660f18fe703aa46f4858851b1f0e00f413a90810a6642bc36c81e0a38f0d442c591c38eda1f7e3f487de83c7470c7c38fe703aa146c0f151c583aa146c0f18f86a3871b642ca90ae8db30154845851b07261b623e8c15d01e51b6638a86d90fa20154845853b0b5e154a8ded1bd1f0e14d4840803d237546de8db8726a3831dc437191bf8e3645c28dec71b0dc61dc47c38535210200f419f851b06a214d48d99080a377146c8b851b98c2a046415347818f0246de3fb87688dbb1b743ef91b58b5e161a8d9c399215900a629990af215a146c27f8067068616bc014858723220eba014c029003e0f841f18383211546c619f84451de6009c00b8d8906a210fc01b90ab1cd6061c03a80f3235f04d409881baa35b14b413c81e6a357185408c8468a3531c64379c7e30de5469e0d287b70ffe1c2a8d2c12d0c62163637e87c70fe503ee32984b081eb03ec00c80f48b1316342768588a34315842c5519789e2154a061c0c5018606ea8bec2b30aa91a668d0871e8d2f1a5c35586988e4b0774140917c800f001c00191968dcf1b9c39247238e461df63e2877ca3471fdc3c047758dae1dd28d0c7f70f9d3f0610a8fc0a33f1fdc393519d8eee1e0a3cec5630ac2409236fc6df0f39466e29d836aa3331b643e8473d8dbe1cf23bbc6d90eed465e2b083aea32b1e143f4879a8e730d1c1ac47218e421fe439c472b875e1e2439551938b1646463c087f70fb5463e3fc8720a31b031c07c47898dc61e228c5c7f70e3d1ca639d87e90e51462629e8554a30f032407c41178226045c0175185822a0444017410b821604240175183876a0fc28c0c74d10121fea19cc325067117de03e82048be317dc28185f094a329448c082bb055e291a8c0ca5117820ab45344a5185720aac15b8a50a2ff45fc20f843320fd45fe8408427214145f606385c3049545ee0d481af032145e60d581b1032145ce1ce90c6a2e3074c0f1516fa2e245bc8b98fa104aa415a8bbc6b10d5608041775171a2e209ac12982671ef545d635886ab029a0bb28b9c25904de3da28b7d16f22e345c412f82751ecd45c67c7825b209145be7be903d04c641e28b6c04501f1) (ReplayFast.packedGroup 6 0x2ea44da8ba524862ae45be81c3248e1d8c382875b07f22e4c5858089097e0c140e1880f02e649ac0a0923b200e2dba585cab9097e0fe45c9924315722df40e192470eba1cb43b1875b0d8e0c1491b880f21b60f74585857d23c24984324872aa4872ae45be81c3248e1d7c3f387630e0a1d6c363830524854a6e086813aa533053c2638190a52f140428885f2a51b08049465295899a139a949c33902e64a463828762a51f1cac250528d848200ba933c13f24cd4a2e0a4814b005d499e17f9266a47704f40a0923aa51303fc09652878b82482a942c6ad0d661a52941c205042d4a0630686bea4ff1964176927d8b8e1afa93dc59f043d49e62aa9277a3321c5293ac7890e1d49ce02a80648aef15dc10252718cba0bba937c653098a1a52936c6d50e26079a935c13f05ee05ca923c305248d49a62668694a4cf192416c52658a6a1ce2931c6c724c30ce433b925f8fce1d7a071c0e901c600ba91dc4b3174148de4da923b099e07342738b7d064a1aac2718ba505e60fec1fc81c917122e4c90c8493090a1d745208b9b09ae040491d831516de48dc37280a5161548de09e8147246d49163689244a4bb053c91a523b974a26d491d86d115720bcc0e083fb17121334270920f08de12145208b7d1736487406d81010ec21bec093525ba3321f7292cc71d0ee5495e0e784e4a4ab477c0965241a30a0aa291dcba915720bcc109821116fa26d45d281c3243a1d8c3af875b0e0a1f9c1fc8b93247649041ee52538cbe12d222ac10708a9494608682a6a49f1c0c385524d8e0e2012925c2410545203e1d483b5101e2e82924c10d055148469088338a48f1b1c19c5245839a134427351e9839a47a2921c4b709862e840a08647093e05c421886748df31be4093524187520ed45d0923f828212f491ec647094148ee25b84c317420504323849f02e210c48fa52398eb6200a91bcba1246b0ed425952338a5248c6805922f8dae162a916c1590cbe12ca915c0db02e148a609386ff0f7d48760e192198d9a0ce2908c6f10ec54806109821107bd47fe0e7849309d11be638186f8a3bf1bf43b151cf8282191c8e5c401093d471e323849ea363040409451ad80a2014c0dd519b8dc21c3a409c1a50f9920461b8846a901f191c3e2480d81a617341264809802a008407c47ff8cea149433b47fd867e471a3fcc1d523fd1fde7fd921883c714940f147f189aa4872395c0730e551fa619592008fcb0c948ef47c78ace472a3e2c4d523611ef61a0919a8ecf00e48d6422d8a5a473a0f2c1d303c907660ec822c83bf074c0ef433b864a0cea10fc32b043d07fe0eb81fe83fb075c0fe43b386860eca1b3c34106cd0db61a0836c83e707540f941ef83aa07ba0f8c1d503e108861958220875f0d0c1d742d5864e0b5210ec32b043907ee0eb81fa83cf074c0f3423383b208ca117c1d9045d0cde1928336866b0c9419a4333864a0cca1a8c33f06a10da61a0836886d70d041b5436f86820dba206c3450819128626a84a08e131d9c38447658ece1d923abc7670ead1cd63b387348dff1d9c37f41a58f8e0692382c7c70e091d6e3e387bc8de31f1c37846fd8f8e1bf2009c75b00251c763ad871c8ddf1d6c377473f8eb61cfa370c7c50dc11e563e287948ddb1f14376479f8f8a1e7a398c7e50e611e9e3f887a68e871fc43a147ad8fe21eb23f3c7ff0ff91ede3ff87b68f4b1ffc3d2474f8ffe1d3a3e4c8090f911b9640486e48f6b20243da47a990121ea23a6c8090e991d1640487448fc71f8c3f347c18fc61f023d9c7e30f651d663f187588e971f8c3a547918fd21e423c2c7e90f091bae3f486ea8f1f1fe43c747498ff21d2227ec7f709f91b563fb86d48f331fdc3cc46a9901e1aa2405c8130d51201e40586a88f9b204435447cb901a1aa23e4c8070d5113f63e484fc8e231f3427e470f8f9613f20d2c70f03491c3638681a48e131c440d246e58e120692009c6e500251b8637080128db71b6c00946d58daa004a8e6c1d30a4a473216dc32705b50b5e19382d685b30c9c16c44a389aa128a24fc4d5093d114626b845088a7135c229445589ae11521d6c34307590ec61a183b087570d0c1d55207865a481a1acc34706b148360ed9210a4130cb490451ef869a48328e2c56723dd46e62e691c4a01714a48ea4fe7864e3f9a321c3410c850f0e1a583c2854b0cbc15242a9865e0aa220ac34d08290bc619682f085d70cb417542e9865a0ba22fbc1db0bed091e0ee824684970774125441d869a107220bc34d082d0e161a4838485470cbc15142a7865e0a9a127c1dd049d09260ee8248849b0774126420583b608121c3c349070d0e0e1a4838286ff0d241bf438186920e0220dc34d08351c9e0ee8726a0070cbc8dc4ec9831203d237dc7f10df51c2e38581a49d8f3b1c764900b0876400a913c50b0bdd1ebe3e387ae8e8f1fc43a350078cbe2e82762cec5200d45de0aa91769ff73fec211843d08723c4a7fdcffb086210b478a4ffb9e5e11148854419869a1062763cffb1ffa11147634ffb887a10e47614ec5a44e3b142228ffaa44f10c42168ec2a44b070c17b9223827e05c2910c4312219487e2228431221d1c1e3b38706a43b051c3268401093d481e32a82ea9f57481c7d38eaf08563eaa1acc04306b1486e197810d05451fbe3f887eea4333c7488d84252225)) (q (ReplayFast.packedGroup 6 0x1bd407086b10d7634cc21d84251a5234c41e885350b8232440b38d250d1a19042f646f180de02520a2c0d725b6348c0918d33263e34a42178d31028a4cfc1424145a5b6048c6998145057a0ac406d934119d60cbc14a87130e2a1cdc8cc8d370de2148c279855518ea17a498e83991a5131d618d8ac68de3051496d825104fe348c69082b104611b761cc8d36852b33ac96d825125f5087636e8716828b33ac69b852325b609440a2803903ce1c5c3ef821d1a724cbc8da421da652051406b92db05e60a1499f8d31043a33ac69b92db1a464cfc69882f30a4609440a2803903ce1c6c37a934101ae06b40d9832f1922062c0b38abf01c20ad42178ae1264234a210ec145085e10ac69483d11a6905166628d231a6e0a543138d330c3a189496d8145050234841418d2518ea0cb4191832f026e1bc493982b517560b2c164821d177d49ce196832314aa0b2c164821d14cd1bc619785ad961e0ad451142958b5a0a543788b348b5b0cb43788bea852b4b6c0a282811a42348c1288ceb1a6e148c0f087190e960b0414a82831a4a0b2c16485ad0de31ac435d86411a4633ac96d82511a6e148c0f087190e960b1408e871523324c840208d29262e47e49398d2c8b5b347c69b8c750646082c6148d390b5a08720a2cceb25b6094469b85231a46078438c874b0e361bb463a832d0d620c8c19786bb1a7a18ec3108beb166a2f0416280ff1852277c2ce80a50fd2071439986f1034a02cc09f8145006a0252379c6f30e324bea9a1c5c10bd94d0605d80b91a62348499fc32d065e4cf606985cd049d4cbe2b1932f1a3d4cee0ef86eb8dd6024299cc003000a07fc3948232a66f30a415a8bbe843b167410e873510154cd62e18248a6670bdc5b8533180da0252997c32d0ab6158410280851a5d4cb6164930f8ac62d9296dcceb261e348496d82551a451bae3758716a2db061c8b6532b8b821a242fa532984263492993c18b02ce2aae5568aab05f22aea989c4f10aa14b6e691931325b634a4990880f1a6e18840318d3d264b14d41ac53218d621aec986c63b263e190296dd313036e1af40dc81ad0a5e00f40f3871523324c84662813b00c6016c2228441085e34f469a8d310b824b6c30c848f082a34dc25291f91a5a0fc41c051f9871e14ec8fc52dba642331401e852f03ce1c6c37a9313023a4c342228d3d088234d407080631a464c3c690880f23da34940b38d3719220cb419782091a3e0b2496d82b316d14c86989813726414c8e22b920aa64334cc691931b101e189c69b531b8d621aec3205315819203da989c32f1a4628cc98993150d621aec69b864103ca1c548cc931b1a524c7e29a931d874a0d6298dc32f1466186498b8399065e4c665b08a3705622dca98bc389074647e429d8d2ca62b1ac435d8031007a34a429a8739074a1902989c32f1a4628cc988c6b10d7618ea987c32d065e092439392a90b8634c466284311a794c36196832f016a02e41238d20a61717048f752e588f24b92984c3030fc94c1e19386490f914ab60d581b125594c169828b7305f22daa982c2fd06062f8a981c2f9020e180c11282ab05421f943a2875ca603486497fc7651015104e209846ca4fb172c93e52fd8c9219da11fc23f01aa170414452fb8072077a97cc6ad08d54bde2fd84770c514bd603f807507b54bce1cd91f8a5e3056432f84b08c7b1b4c31e52ef8da64b9a976c1cf252b1b4494a52eb827e192416b52e9899a1b442cb83170d294b9e0e684e4a5cb04042fd8452a5c71d3c40352e18e3a1c4296fd185005e08dc15352dd84760bb296dcbad0a9a2ec296cd2d92172188c8b552d98c3e189c85e52d7823211b296ac5fb0c59034606880cd03754b4e324864717fd4b4632384b923e94b3e0e383030d8e0adc19b52cd865a05340dd52cb898e139a4f7c9ef2596311c1fc8c34a5970fdc1fd8c5a93df28044f783f513d14b262498738a543041c95052c784a24aa48b752c5809203da961c2d925831d3c3af4b0b96160d4295fc2ab13891cbe2e185f285b7478439782daa57b13440e691fca57707248f086cd0e5a1d7419d52b9828212ec8f152b781b206fc0b852b58c8e19da959c6b30c1e185490584b0a563010403252af81420c548fe52ad8142062a955c2251fcd4aa60638246a54f046423552a5821e11aa951c34d069612ba950c60305414a7e1de815709654a7601080f0a4ff0ed4921526b8bb6037c7a1525d820e180c40952438d561abc25981b107e148ee3248647180148de926817297531c143aa472f8e9e1cba5d0d24d0ce9128616c8ba109412e96193874d0dca0b5c07e8223054d2e863ad87549737050424f4b93836212ca5bec09116df1bbc3b94b0b8aaa230e8cc876a901f230c585880f246e07349228ba916fa0be45b789b5814247f2461cba5118626d25c4c04101ed230e585880f246e230c1fd83f917122e4c0e6924523d6139c2718ba90d8212145be8b9b03920ce43b1875b24ba2e8432384010972438424f87f1237204f41768b6ea46b495419d520f865a49fa803c041235a00ba585c4cf101d2ae68768f05088a430a520c6fb0ec20cea407c80f161626d45be8ba5157248dc46183fb07f22e245c986d109ce138490781a7090a290407a8b9b01b6401c5d084bb08023c1c79882f7237248245b750078ca648d2585c4cd101f) (ReplayFast.packedGroup 6 0x15bc03c8d710ab614042fa86630b1534360a2825b1a1a350c14880a1155115be2b78d571a9a35446c1c5312655350e1048d429a1b096c297803d028a0cb419782c903ce2d74389829119920b248cf91c5065a0cbc5ae8145052211046c183cd1b1534163b287f48e771e7467c873b19e1339e3658cc18c5a1fd43b2833a97831b2c19d473b8e7632325d8c28306411cee108873b19de0514148832d065e33cc6608285041233b41648bb526f6061c68682150cde345a39dc73b19de0514148832d065e08446798cc1050a0a1c5d885e71a0a2ecc5e0842705ee34340c38ac69983094c0a28291065a0cbc5ae82c9041233b25d8ccf319de0cb41978285050e179c5d98bb1059215bc676473b99de0514148832d0c32085439d825104a6096412b8cf31a3633040c2832117621a3468284271a191cee10a861919de0514148832d065e339c39d811d057a28cc5d5934f1786174c68d8bb105063414679842705fe34340c38abea69f345c6778663063a33cc14382c9176233b4682934f0b7603043ed93778e6e08c239dc61919ce011410a8cef028a0a4439d8d1b085a10fc6828d0d0192061c07c8211050d1cee68b8bb11a0a16ec0608421084e08c46848d0d0e76061c3ef93770be20a0c679937b059233b403c85010a2217b29bdc32d065e2eac5da830515794dde196832f0cc61a34679934f19da0b2409b8a44a69f149c03c855b0b152aa6196832f16ba2d7c17b8aa89763011468b86b70d6206cc06485c108362ec468684b31a7233b49a78695050606148c3534f865a0cbc2f8828319e619bc1648bb497631704064841b008a345c196832f030e03e41418cf3099217b428080791a2633b42d782c91761339e677814505220cb41978cc1085e11142208d051a3634342e08ce70d1a33cc1428b5d0be60b24280807919d9339e2f882110509335e0f784f304611e7699f879d19f2341466b934f1a360a04673534f8f3a33e499f842d1a09335e196832f255209242e18cd699cf10bc6604cd79a3633e42228cc08f3b4d643ce8cd719ce338499f842f1bf9387e2e1827f049137e617f8baa99cf1e746e24cd78f3a335c6e245dd85f2177266bccb5065e031c392933f19ad287e15982bd143d01e6196807899af011466b8e050842109c70b934f1c3d335e0228439085a10fc6fa934f1bf11e76196832f0f3a00f466b937b2551335e3ce803d267e0cb4197937719ae10b467385c304924dee128937aa6ef1e749bb803d26f7079438d877126f30e641a853778f3a4cfc196832f04a209e412485c3085e38123cec223065a0cbc3ce825125524ca413c8cce8f3b4cfc6db8223065a0cbc3ce92a9265236fe2188cce8f3b078464e87170e2a1f7c8cc82151b9216bc6e4933f1b6e051429e855126ee37341408ccf085636fc1e682090f3a161a2b7c32d0ade01e29bbc6211afd4dd636b8586a6e714ec2d783930aa54dc638487b125c94dbe31385549bd7158c2b08d531a7237aa9b6cc931a7232929b5c53b0aa54da62b193678a3a14ec1c985af0aa6496c2c3519da33a0eba9b2c5c1240934f63378d3ca6c70b246a35361a4b20d429afcbb7056a303a9aec06d00de351c69c8db2a6b709bc0f35359a6b2148c2908cf8a6b337142978d12a6af46642a85317a62e1f629aac0c7049d4d4e08092d526a31634094534f826e061c079534d8a621a242f6534b894a10529a4c621101d4d1e01b835116de4cc29a2c015004203da997d2770aa14ca6196832f1b9a4cd46b0407980f2081296dc06d012149ce8cc8552a38347041a851938e3a45c269cc32d1a6b15e404282049a631ebc3e64d2f89fa1c4c0f04d2da4ee154a675c52304da33aa694c567075d34962918ceba4f20792662c4d901520692648c965056625a236ec6e10e35078e0f186dd1c2e188470646dd8c4e188c71341e39b12363430f8d92828b1b746948ceb03c600d464883d31a7214a49978d2523261b746948ceb03c600d464883d31a724cbc0d992730d6e0f242598d2f000634d40a28cc5075e0ec41f1849b1a5a34c41d091ef0a060d620f1c6dd1a5249cc69a81e31a720f4c1e38c911a5e01bc96d871b0dda02540b69328a5b733ac96d825103bd4d061d0835883c71b746948ceb25b609440f18c91079234bc6928d3d8a52079c36b91a09a4b49cc69a8145198a4b6c3348d2483c74cbc675852924e634d40a28cc525b6094480587170fbe162c0f18d258cde34941418d3ca643161c3f093178e3a0782939cceb25b6094436e8d29079e0f141e88d391a5e3244294932f006a402c03791f98e261c6c38b91a30dda1f7c1d7809107f2161a36ecceb25b60944297803d03ce1c6c3b886dd06a134de9238d33a52205c263ac06f06cf1c6c3768094852b14ec1b34145828a34f42228d2918ea14cc69c932f052a34dc38b87df19d614b48da4c75828a34f42228d29087a4c746994145828a34d422084371a524c7c699414598ea051427f85350a6234dc6948d39085e34c48fc82950e361dc4675803923b947e61c4838f1a5a348e22b8d1f80aa0e1263ac145052a1c548cc87132346035c96d832d18ea34a42178d310b824cfc142868d0bda34dc30c91f91a5a115c20a92050932129401380211a5e4c5c1c28509040a347c690c0730ace0ec263ad31d028b4d0496d8251028a33ac01c82950e36))) (q (q (ReplayFast.packedGroup 6 0x30a29fad3f51f9950a60218064a84f014c236542589921a3aa11c15905e150866828336a83f0cdc6828630a83b016422f8384a837308c25c8c2aa8331b0c2ea862ca82f17f407f8812a82b191c3e45409802e5022952c4892549504e35786b90bd218eaa08c77506d9503e063824aa81b18848b240978bfa18c2049c0970006024aa05c5d5057241e2a04c01f00c9501e02a83829187230c1a852f38a424bca990c52926411c862dd8720a6a711e49a947fd8a4e1ff28dec1c923791f1e3ce87c69b4714a46d15405806a4af29c2c06d2709324e1318c92a36b14748da5403838a4a22935c4bf24d54f1e01c93c6a67314f499c53738a3a4dcaa00c52723414ffe28e8da2998b0cac66251cf8976473a9fdc52f27f54ff608a82a88827183420952eb85fe4baa974c65525d14b2e0e692caa48f070c9235299839a4a623b3c1d30ecd4fee01e8350a7f34fe49fd88f505ee224a9fdc2f9060a21da9fcc8e3121e0bfc43c53f787260e647d153f5873a0e4c7da53f380da158c0fe53f1877202ac1f753ef808204dc07b53ed808214d41d087389ad714846b552a78c2a4a9a663c255198d4fae2fe82a0a7d3053c25853e7839a138a1c0c05907014f962b883c2a7c7015c0dd51bd866646f43f453e181ee063289cc38b073244e29efc1451b1a354c6b682c9052213ba3e3c7c719394f7693e824c90bf071c094485d90ba217c28c53db838607240e3895ea7b3037c06d8a3484f7089413d53d78b4214629eac4c3076a49fc27381a7035612cc35a83f0a7a7170c2f653d18d5e1ad434743138caa08d418982ed035e0a8a9e7c5b504614f363f7862ca797170c2f753c98f521faa9e3c26d03cd1df63be871aa327464c3ec538380724e0a9e2c3890e714f0e3ef8582a38300f48e053c1808e1ce29dfc7cf0a9d4ef61f18c32a77704a49d5d1df066d4e160b68094a5e70e6c9c292f2843b158c291821d27554ee62c486d720154eae01a93aaa76f09d48ea53b5818e03c29d9c3e306d52dbe5b78094a7631cdc11753af87c61f6c9d6d1a31b054eae28e9170a6f314749bc53a98b760a4411853a784de203a9d2c53d0aa5464e2919192a74700d496b53a18b860a046b3539f818e09329cec03522e1475629191d4a737170c063828104994e6631493978fde1f2a1b5c04f0a820daa36dc6db0f0a360a9cac66f0b154e4e042857907854e46128866306414e3e2e1824ca71b497c339538b818e03da93dc0a924f54b8e32692e325554e263668334a70f497c33a53858fae1dc41a851b9869a46e29c1c27903cd4e0602a838089a31b4426892e6a6ff040436582bd24694df632f815905dd4d3e18282ff14a94986363864724c116e62dc86490465230e4618552a6730e6c290936ea657013c0f851f980de15848fc51bf8dda46fa371c6690dc54c4e32984aca5af148c8b852bd8a3a4dcc93b9170817f0d1405f806b0da94a4e2c485870ba64c4a8c7c14f0969368e2b091b49b0701bc2b083ae9aa3112430c84969963020c04282ee9953185496b431986324af239ec20102aa0ba2390c0c104b608cc39081e689df1cf427781e10e26467c39b8d828e7b08bc99c873d0e32077a650c4ef03cd1cbe140872e8f8f325c3e3825519311f1e6a88c9b0f8e32c4297803d028a109c65485c1086632b49918c9919420a442a0804f03ce07cc8c787148f8f0a0c19681890f8d354601e852f03ce1c4c8cf87371aa24db48d1918b028a32641488da3046213d427985b10b7607cc654800923de12641d84da3828a002c0f9853d196935460a282c91aa2360a6c5c5c1094a47ba6c1c22f03b213d400781fe9ae314bc6b5c03d03cd335e3658c89866e07de682862c80f301e40fb8c88992714b42da81e704621c8639b871283df324c38981e709de13ac118872103dd324e8c5873719ad32261088c9c83ef01e439d879d028a00f42978211192e322413080b903ee324c64c829103ce1c4c8c58737046213cc2d885bb03e632a4025804f194235ac21d8cac9ad70cb41d18457070a481428480270409329692386e50eb907de05c82610a5e00f42178441087611146548cb1195a32f42e08c99028a0a440f3871323161cdc8d1823103b213d427981ef03e607dc025804f19420e8c22b8381082a0f8424c84a5076632926a2c3a300c931ee0e19292955314bc01e91708f8f1a3419040798e761e7403c8d9719361f1c1048d448f8f332c6b58dab007a14bc6ae826103ce1c5c3ef85630b16198c1428563088a36b401e852f04c2079c38b87df0e321d2c38991a3233e1c7419f8c7b028a0754191832f0be218645548da71af6366c29e829100e61f1c8e291a10e222d7c161821b059e0b441d786c70b6e071c08f8cc50f9935ae6658285085e11042228d9f1b46360c6d64d678d12355e29885f4955311041e68da280f31cec3ce81ad036601e464b818b04b60a145544d43828a07541968d42955305145548d51852232626a1c1eb03d21c4436a855b1a1b019c10240798e761e7403c82850f3a358412d8145065a0cbc1048d4705922d765ae82911afd331e14882c280f30a146868cc7088a35dc2178d670b8211046b582730a5e00f40f387170e2a1f7c8cc80791a86198c3448d711a9b158c2c54d43828a17c42fa86190a6235b46b88d418a7a15be2d7855080f335dc6b385c11a82) (ReplayFast.packedGroup 6 0x53a41445565aaca111421790a8aacb4224218907eaac710bc7e55561808a53a2aafcfa71d5e10c47d8555185ee5542aaec2b3149554262e69508a67701b499d555b8a52079aaacd0ff06d64002aabc7cf26e555562f58536a9bb2a14a6e5553988e0acc5e55551827e31eaaa7c2b5177155361cc839320f5286615a94ac9417282c50c554b838e0af4aa055498d9654d419d554781a2105a505c2bd14155376a6e847f08ea30f2aa2cf31085a3c5aaa1c52305b95506366833aa38314bc8e04baf828204fc5d7553f838e049aa9ec0c701e5301629e8d249607006c01581dd2a1d2b1e3238141097a127a50ccac70562286252dca5b05622eca569cb0305f20c145694b0396060bdc602545fa8be0a32548ca9105622f82a9dc1cf0d5e122427453cb8a624f2a5d4c2fb1fce2ea495c553992fa27829f5d3eb2a6f067416b55359a0a18baa99cd05283154c6240812aaa5f278418389a8aa5b013c0f9543f820250fc96a550d86065432915c4bf24554eee23c93baa4cf165c34a497d92fa25fc17f89c8a3034604933552b83521392a94c041018a03caa93c2fb05fa2b8aa92d1ad1921548e18182fd17d525f617c830512f954861cc85212381547e2ea86c303920ae4984951d9a0a4b52a8dc489027554662368496a4d3165c9345517838e06fc4bf5515861e0bbaa89cb7f055e2f0aa88cee9207a09847be550f81e60a12a86c2fd17d1542e3f38670a9ef53dc52f550981a6106aa16d42d2a12277c15d8968aa130adc15c8974a85b203c4d482bd12c54afe95f942d13bd4afe95f82b90566269295fd2bf101d517e187945ea86b50d427452698d6a1abc18e9268aa0f0c6c1434c91807e01924e2c9c519220af415a89b8938b277c4ba82b113895416a828303060a25eaa82c98d060226daa81c3f715b154060d384e6a9ff1b2c36489dca9e3135ca7854fd839a13a2a0fc1c3283d025e318809729f717ec4df541f8602507aa7cc66f061953de15d8b72a9eb06a41544a0b941e0acc5054a4594aa0acc52254f39d6a00d471d54f18bf6175498387eb25ed53be3668336a9db00f401c8f14a9d71b2c19b4bf985ee2fe2a74c0c901e5539e17c8acca9cb170c12554d5a9aa2dec5f482fb15bd507e365941ea8a7293c1598a66a66f514c99b54e3981a311c15e8a72a9c317ec2fe8bd8a9bf4ff496f54a789ae529aa6eca6f08e629d2542c47d08f611c454245738ae60812a15d42b16f5169627f85a4a9b730ac56f82ff17d12f1e08080ff178d18cea41863295ab0bd4180830315a94eee08093baa9b30af415c8a36a9970ae45e654c9a99211cca6545a58a021692a6bc305156d30060a0813f1801502e181940a95272a4c1828b0ca9ab535455b82f716d9535618082f515a1534e1808303154d534618083031601533e03b80750375533611292a0a99711c460754c9984211ec60454c7922223f4480887b11ca1b0c2e984d90bf6527aa62c1dd0509530e01380f2a9830ad4a5c54bf8c42457aa11c1db03ba240ca1188e2a97b50bc46652fd857a52f28c0d18125f952f623f81288f4b10043d254bb869a4bc44a85351a6a218c2a5cc6c32971522623f9488a97306fc23f80db0ba652b2a5bc40f099212c2a5ac301257152ce0e18301066d52c60e183050fca3414a4a54af8a1614442d2412981b6071c18284bf0fca1d843b186fb0e0a04a2a56c0ff0bfa51b2a55c2b7101d52a60d484688bdf17bc8b741f7857a4b3c2ea81f6a49b12fc92654a78bf64c1aa52c0db28d9528e0a68311294308d4176542f83ba0a92094d42f02511e9623f92e5088e1e943d5549fa60e192417f949d8ff619d2a4dc4d7239e191ca4cc7b7100d4f5e2d193d6a92f08f417654958d86174c31654939e6a108478d54918d7a030c079548f856e4eeaa46c5e10c7916362c6885ea917501c95253bb838e4eeaa44c0dd0bae51b2a3fc54d28fd4eee06c83012775521e02280f2a90b1abc35c85e10c75520e1a6834908c952060ee834d0b9a146211cc239054d51fe1598096a8fb08e4928469d8c9a051c24f4633822e11aa317c6330d3a18baa37d46f166d51ee17c864928f3174c33a5477815e06eaa3ad3070ff55146235945108c951ce62585d7171551c63238141249b19d49268170a8df174c59a54618bb6203a16ac64905a944e63f787e70baa5182880d13922460e4c880546da6a218b2971c4d525c551ae3d38446a8d3009c01080aea8cf08d48015465820e114aa31c0db01ba2ada971c32925c5518633986a10c59517e1278288a8bb01541f7545b87163eb2a2cc1a70961515e2008452a8ab11fc23e8c46a8a70af41588bdc89f713ec09654518226106aa27cf151e420e3c79d53e1804e052c9f0544d835e0a9aa25c4b3095a054c9025449a3be217aa23d1ef23e5511606d8f16a887131425954418a7634929d5c1c701b20c049d5812aa87f1634096543d82b2054420d543b883611a281bc12d0b1a18b2816c119055140ae24386409d4300840324e97a06e40ac1c7902c9d273a84749838f1d2d50e64d9943787ee2e42995c541265550d60d4846aa86706a4274543183860c143f251bf8f6e1d7a16ec035237e4b6a049c035237e024a0ccc0d9024905de16e828882eb05d40cb8176825f00e48b8412b825e0664095542f833a05c2a16c9b9055e26a2a15ca670576)) (q (ReplayFast.packedGroup 6 0x1bc71683d3197d4f161b48dcf00924f12ae1cc5b1be60da46e784d909aa14cc7168561075657068d187db27fd316e1b48dcf078a316a69fc0c9005d316e69f95c1076a316aa2cc39d1c51316e7168e2106d2373c02494591c5216bc09b945908de035c35384d90336068c34f95c323d2305c53e86d318b60af4a3655c3a9d203cc06280fb15ea12fc62e545989c256e49f384e30d5653a4a2c55c19c420da46e780492b823864adc93e729d2107c70355c19a7e38b426c84d51c5216bc62a8d3f1c5a38a42d784d509ae318469f8e2d06d2373c71485af0092121424495c106f60192ae0c4d51bc20e4c6204d3f86d20f1c6e7436986d21dbe1cc8e2886d3010468e84d727f61da43b7876b0eea1ecc8cc8369023a04dc6ca8e190906189c714436986d2135c0328e291a7e365432193391bc20e8c70c436989b2135c025805506d23782ad9c4d92b6556fe2dd8230a00f04d480353b18522077c277871309ea4ec2adec5df0bca4f5aaddc32f0c161afaadcc1cf09c556de35783f2ab6b49f41245473a8e651862e994608b8b17242e286be9d6f10fc2228eb6ab674fecad983fc975308945d455b38f221db2ad8c5bf0b7a1afaa8ec1c90d96547419d55af8caa0bc2ad6c647097219c2ad5c2ed01aa197c32c84149b1336240dd55a7839e1b4480184892356139426295088c0b181c3028518ab4707241588a41280554d6304881186e22044a91c1b507e553c608085fb0d960cec3b086fb0f5a1fbc42f92e5086218b2a53c1c50259477e8ef9540a8eb078c4075439a08242c41318f86a83700ac90253ab88c601641c253978c1211aa981c30518f54bfe15b93aaa5ab1b4c24884e0813f03bc04f8192a477151435f4b83a60a56ca5b5c3dd07b22806299873893ef124c27149f58da6125427246518936310218cc319094626ac1fa89ac89470fec1fc8b80863350e45c34097839a133c27180a1099e073404b86d106320c7c2cb8695032219440a59282812f124c244849508de028426781cd09ce1b0435686ab255e27dc4fa8a0105e6480410983dd075256bc5b584a313c2280c92480968947128c5848c1107f630aa584c1c90671128e3b1875b1612128c5fa83fb18052dae0a793e9031a482c07485030e712c2663483fb187d128e584864d09452c2662283fb18d9128e0a384010945280624984952b5e12542f88493161228046088b8b2b6656c2584cba718062c246154a01892a17c450083fb13c2274c584c5d705720bd483c4a0187f626da4fbc31b01d6064a4fac4cf039a4abc27386c10926122424a846f13ee28044fa83fb099e073495784e70d822c245bd8b6d03920be419c875f07ee1f9c5c8947b27aa12e4ad54b09899e073495784e70d821754a8683f71612305c60f8be927aa1924ad5941b294e19d2584d50d0572547c19a8c4f17fa1d7c9ea87e72b5612e4a3d49f5961226cca8689dd0572568c4fa4b098a9a2c244d489a7131e26bc19286490b3a174c26b85fb272e4bda584cb0905fa0c0c4e44b098baa153458489d9057254d419a4b098baa153497b87f50eca2c24ada89c8961317542a692f70fda1f9c32494f10b5219ca500c4cf039a4abc27386c12b4e4c145848a0113aa278c4e58997064a0ae426b85fb0c92167497f833496134c145b58b089403133c0e692af09ce1b042ea83f91402302461782b927aa0cd461c875f0fce4b42500c5d509ae17eca8f8b2b180e2f8c96a859d28e927de26781cd255e139c35684930912125440789f7181e27a461e8bf303924c0c9248bcc93ef133c0e692af092a203ca9184e70d82124c24489ef27aa48ec2ed8b83140227dc4e889fd09724b44a53d2390fe12e0e1fd8c2918d6072425c938706712daead68b6b17061674a53875cab6b0ae419a55b398220bd45fa55b18572175c83c55af940a312c1fd8c70ab5b2dcc4d581c9243156ae6118c6113f6547c5cf55a9897210048ab40978d924afc19a87610e8e1fbc04b854d13c626ec4d589cb0bf6041c11282a0ab4f303461d89e7170e547c62451a98072079c8d480e0a4230724aa4511da23a10ac887423f8a2a08fa059d211016508fe28b823f005d56962e08414a5ab4f54605924525a230424faca0113ea26cc15c85d725a9568e6828334aafb55f489155a1899e4f9aacfc5c3049d56762d48670ab37165c34b559986061b1c9c392ceaa6f1d843ae87470e9a54dc1505597863a1a5aacac1cf092a564e36984e88dbb1b740ef533b86924cea96ec0851a6a4b740174be595b22f9417f8c1a96030be4580554daa9a42141c5908eaaf70804abd556b8a5e55aaab0c1872ac1545e0e29516a887194ca2142398c1e08e2ac8c529273951f6307947ca05b185481644138226104a949c51f2525509e02a9426ab1f0a143458288a677150c28c4949806a4cea49cc93908022522ac6d0e90732430aac5d0c324b23e62ac4c7f71ff610ec2108f36ab0f0104a48558587160e6486855838a660d62ac0c12d23be0ccaabfc4311d1555f68ac842f1e8955ee0aa9514aac755ecab18ebcaaf710b42228eb2aaf30b247bb4d2980e634a2abbc425086e455aabac43d086a108c7984fc59f8a3adc2188fd6aae710847e555719dd63bec2168ef0a4b335c492c93faaadf0a34a9e8286aadb148c8b5556b8a4e14847ec55698a4614a42979120aacf) (q (ReplayFast.packedGroup 6 0x1ddc14a93411bad33fe36984e099bb0c149314cab99be10f47054c8f886a323a64ac56d0a31322e1d48d1c875b085428f87810872136426a8c9506a21114001842d075a32ac3c18c8b0eee0a5264ac7692346330c1058c948f0300dc65f878106a1329e10a8ca70a3e00dc1a8877304261c7468193b71b39328e6558c8b9916328c2858caf19ab0e8c6914369994e37a46f18de706d23352661c4d909aa01cc2b383b2996f01549d647c39a46115c2858419241648146958d6319a202d401c8c93052236023b7c51f006a12ae9ad8d808123048c27f8dcf0a6612ac1c480911c4a0e4c1ce8ddd1c26348c70085331a32146c2148e1d07a20f1465d8def006a32fc3c5871d26b63642048c51b0ede34540488e0f00861f0c1e284351c3530ce36884e081231dbc68a85030a36136426b83570f860f241e28cb71c3600d421486691bfe363c389871b0e2e1dd437687df0b16162422184f107f6338c048932300120dbc6ed47c39bda15841d5878b0f0e468c38e86df0fb6476c6d48c331bfe1f0c70d866923411f0e1e88cb70f86571a619c4d509ae16cc214840d1c3610c405a80c119c635bc0c4827d01f11dbe1c4851b07260e742d7876f1866010c2148cc31ba2379c02a8431245e3352661c5b309aa135c1d58cdd0f161e1c335871d0dbe103421885db000a02d4aad8d0b1a1e33d4661818918b704dc0794c3389fe30cc62d8cff0756468c3ed8da299ff379c6918dd099bb15841d591910b05316e6f18797ab820eaa3b7c39d07260e241e4879709fe30cc281851b078a1dba619ccff1a16348c683476f8b5e1dbca0383b518651dbe6518dd51bae374c334876f277130ce68f8c3318b637dc8f78c8f8886337262dc6690b5e115c65580350b121f8438e935b1b0d30ce6fd84571c151e5e1e483930712141c282851b09fe135426b85b3008610a41e28cb31a1e375c01a8055280e316c1dc86df191e00ba3c9c4d9075613061fe878f0f0512ae6e7812309561e5c255812308de373c3c985af0982136426a835307a20f246198c41248613823cbc79309fe1e5a69dc2951ba9323e05a840c8f2f16bc3cb87d5852a1dd4aab47978faa13546ea805507421e5c1c14c878f2a1f5c2ac47d589b213541d28c330f2f4f5462047938a66130428d87971c261e4c64347978c3e1e5c3d987d50aaa14f469d4c878a660e946438ce507a2110c70e4c87808e04dc64887c1804203ca3c9c5331a32321c26085030a361f0470983d11c3a1e4c9c18ce502f205fc1d281372a491f0621a83d11c391e5e30f84d7090610d4211843d023a3874700956119c9130629985030a36323c26085af1a32133c65d8e1d273a1e4e3898775052a377422184350852339470993231c011306647815d0a66146c26c84d507fa133c3cb87930e3a1f046ca8d731976387426085db23a935ce26a95c31ae632ca6cac4d51a32343c6b9c6690981323e299850309b213546b98d19191e16bc1fe878d0f261dd48d187c1052a32fc67f8d03078a343c21486690982341c0b484351b2a330a6b9c5330a3613fc6b98cbb0b5e136426a93bf07fa1e343ba91a3052a0eac6518ca7280e0ed462053bf87420e946518caf231314ec14a861f0eea4efa6b9c5330a36570c6b987152332364469d8621231135ce28d95c30a664754128827904c63394ae28d72ab8713642d783fd0f2e1e3c3ca871d0fba1f5c80585870b1213c42ea854e8957373c09195c30955571e805876704a2461c67155c5809246323e1c0350ece473467181891b5112ae68a8cb70a66389428385050a06146c26a835306ae12ac0ae84cf1c3619a426087c3200f1c74ac844ab996e00d471284ab078a37b48fc8d8fa01609bc6c744ab996e136426a8e1b07ba10a46ff84ab15ca0ed457444ab990a05a467194e9019247bc1de84ab200d570e6e785331c4a146c09183d10792386c6f686690756468c3ed91a0a8b301549e2c3a3275b0104917c13700c938b62d78dc69c53158c9174e218852110c6dc932319a1386626c85af07f9381e9fd843f1a1d37ce22b850309fe481401083a3070937863bc87750f0a1da41d6800306a1373e2ca8536997f136426a8cbe991732ac6458ca3264632ba6aaccb7041e35526cad3231a15347670e8cbb079a37ba674c42d1bfd334e03d802e8fa301042d984d509ae00d4ac887130e361e64376840d0846003c05a8dbd012a04dc3e8477b80ee46bc648476f84a209e466980c927dd0da609b9560824738a46ca8df31b9e1dbc1b48ce909ae34741d283a11c3237840918627052a120c3d9877a9a3b37cc6e780431b2a1dbc1b48ce909b2280471685af0a3a0ff468e87968757136426a856107550a5626c84d7052937ce6ca836919d200ec3b78e290a420d443b98d1d8e3a4f1c68e4cbf80de0eb23b7ccbf0ede373a65fc38906d233a40218df3197e516470c873909fe38a41c98de11a3e115c703842b07a238826f9c36919d20e240218a011c5a136426a84d700661ce471484ff0a3634741c9839d1bc2386468f84571c0e02ec62d86df081a10ac27a8e21236a0f143ed93ad1be5316e38c917086d338a41b48dcf18b637ccae2878d09b2571c71685af2b864f141fe55c786d2373c62d8df309b2135426b853307a64f1465f806f075a1e0c9a08777052a3782ae2c4d909aa468c1d583ad0ac2) (ReplayFast.packedGroup 6 0x6840cd81a309ae32bc1b48c1d18ca118463195930da656540e6870315062bec61c847d01b60c14255446189ae1354657836918ca174c0914369995e11841d682950122048c3e18cb306d20dc43cb4cb3ab261824a5447d5a5220cda3c6c2bd09021f52230c3ad09aa135c230878d123231923c6c3ad09ae1354230878d02461c0c36985d318c51c0e26b84d5183a53f457d830519661c0c3af92469967135426b91ff150606840cd922a88c30eb43c6829502461f0c1b88461195e18f41b44caf875a246636884cd09c11f0e26c84d5123206a40d581cf039a11ac9cb86b907e6305462b8a7b15e6036c23f87c29233564c27486ad0d5e1b44235952306d11ece1b985a307e51e361d6812309aa1e3427086d3195d1e363c683ad0f66133465980910246135426b891919be3364630491989d206b41a684d909aa135c61c8c31123231143048cbb0bb64f5ca468b8499bf0eb426a84d707f627cc66cc6090c791e36266812309aa1e3265dc34d0b8a0fcc1f8841508360de41db802b0a311ece2668cb3075a0a5404881230d5e1b4c1b487b307e132ce1d6812309aa06acac984e9195f1b443c6c78d195e0fec63585d318d932be4fe85d313fd1ece3d98e0f078a329e21c8dc699470edc28c47979bfe10b42188796985f0fb41f786b9172706d4236479387da0fbc35a8b928df347e4805463182b2494a2c6d3d518a50eb61d68491052a0244091858d09ba1eca2c6c58d075a1b4c26184e689571be491543ad8c6211bc14a812309aa135c3c98493075a318c54185d318ca491457d80db0faa0af460e43ad8c620eb4091865b27aa136426b84aa8cb71b4432d47938c62048c3c984c309aa135c63184cd0ba63192613c4d5190d18c60918091052a11bc2428489090e30bc26a87b309861e346438295024613542e98a8b18da18c4613436989b213541b44c2f899a1eca32dc4c52a02510a32bc6570cb614623c9c091052a1ecc09143ad875a0a54048812309b2135c2c683b50f2630bc62884910f6530be1d682951c3616341da84d70f261364609846f1946048a4f6cc2f13da0fec6274ca389ae13642e9844318a64bb453c87c3857a1f523c9c3ad052a024409184850f65163623784d50b1a1f0c24284890f2629c44b88c8b87f62a223c9c295024613543c9878d1886302c92282bd15d2036c3ea479389aa1e4c643cc6b18e70fec4fe4793852a13543c982b5057a40b45de47d58d4e066c0d1869f26a11f466ed838b1b8d18c6353819b0d3e0af43188d052a811f0e243858c8f67386c21f84430f2f371c671876f80921ce22c6c4d509ae318426b84d5183a11bc14a81230ede318c26a84d70d4e068c34f85d318ca4bb49228a8315f6036c15e858d0c611dbe26a84d709221dbc61c43ad8246135426b83ad0986133463285d318c6124461c8c610edf0fec4f944ab98a2174c62943ad89561dbc14a812309aa121424384cd0f1a0e2c6ed812309ba0eb4267848908ae1114216952919b11e4e353819b03461a7c8d247778d720f9423643ad8ede0eb4091877708b61e4c1e1801700fe1224267844529d231cc0dd47938eee115c3c981b90d7a0fca3c9c76f0eee116c0dd83e9015a121426d84890b8a106c00c80648f1b31142e98c428f03117c1f381ba8eef0a5467481228edf048c14a84ab094a33a2255c295078a371a241c01b005603ca1ddc01729850eb61dd812309b213541db8487099a0da662b85d318b10a56241876f02460eb41b48295193e1e5c1e68db4852b120c255829502460eb41b48cfb06d21ddc66887d10f6636e23bbc5af0ece1c5c38a87df23324a4a3b7c76f0907120c255476f89560a5409183ad06d237042148db919aa142c71044ab852a048c1d68369012212ac1c9876e89570a5409183ad06d20244255876fa63a36c2255c7d507590a5609183ad06d216bc26c876f0eee1e4c25587810f1a0a543bc87918f220ff23c6cdb1078a3742255c7770b5e13641fe878d0eea12ac21a8dd48f03147c70591891bad1dde1c9839d1ba91dbe09183ad0b5e147c26c876f073a187c64383fc8edf048c1d683691b7a120e0489340882f19a42c443698b5e0e6470c879308721e343c787750ed612ac22291dd087e10b401b8ca306d20f3470343ad8246147c3bb83ad1b960e6421c8e13087e11142168e1d19ca380420b84571bba0a543ba84830ed237bc1a880371915105e06484c3082d0eb610a83ac8907136426a8de0875b1ddc09184830ede048c1cc83ad02460e64653476f993e36d465f876f0f1512ae1c982948907120c3bb84ab02451dbe38e876f19f512ae1e587811b82110c2148cd11b7212ac1c98db12646142c66a44ab87961e046e084291b72327c28f8cfb006a1ecc6d882950efe1c7425547b387461f0a3c0c51f073210fc2228cb319be00dc1a887690eea0a54a2c8dd689071ddc091821509060f2c3c08dbd087e382a3c0c439086a3702241c51f09ae0f643c0839d0c3e10e464f8db5197e1e1c3d98483087a108c08e8cd11b72010426794e88f0336f46578de707321e023bbc0911976342c1e983c71a0e32bc6f38cbf0f061ddc1ac9341071234ea685ccbb1c26341e048931c99770244091839d1a0e10d470e83d1078a32ec6f78cbf0f061ddc14a93411bb9341e1e983cf078e0e740488123086a32cc6f48cbf0f06))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c3e88653077e12c4a0d85188fa3135426b8c1d057a2a0a3e1c09109aa068c34f84d70a6255549ea8b97183a523c541465b8cb64f543bb80910a6a14c4aaa83c102461a9c26a819b03461a7c26b8797172e47fca448a828cb71ddc091809109aa135c3e18c1d120223fc262865b08be0efc27385bd0a3206ac2a283f28f871a9c1e0869f0122173c09187770f3618b43fa876503360cea3cdc4d509ae11bc23f84e909c2073c2628a828f0b173c179868d29d613843b0846f27991e0615994b08eef47a4091870327aa1ddc25b80910782048c2e786a70d46135434f84d718ca31843c084e908de1e1460e4797812214d427f84d509ae30e468f82e48f0b4bf41828a8323ea47fc4008c390fde1534314478189aa135c0e78c1d25fa2a0a3bbc3c10246135426b84e7039a073c38193d51506307497e8c648e07135426b93d515f518ae2df85c127d116c60ac865f05d91686402854b8eca0ce21e0c12309aa135c1e0854b09c24f5438184cd18c9152e26a84d709224f5463143c1a7aa0f0222fc653098a1afc22ec1ad09cd0fae18282e08783048c26a84d7187227cc09184d509ae0fec630412389aa048c0d593d5078213a4242848709050f0630c81230356024427383eb078214d41e284cd268630ba1e0c3eb024606ac274846f091212149ea80910b9e1a9c26a819b03461a7c1728a7107ca0f021f5c123035613a42738489090a186405681b901220fac1f3845d2b621afc9a6867f0bda14d422f45498676341431544dd8732496222fcc9107b50eae28385170bd9048e9ea812286d30af481b42e1897e2e84915412385ce048c04884d506d20b841f883ef0b420d2422b837106f6121c22f83ab0907321c621445f8a6a1ce400d85188757121c244846f08be13541d5445f89aa120c1cc854d1b722a2422f91e92b0e2bf406d8cd08907371c6ff842f084e338c70d804109ba47a4a48440f8a9a36a2170c123090a0da4173812308de024426a840f05c2115c1728489090e120a170c09106d20b9c207812308de1354243848905c2120e62183ab94e20eac1f2c2bd18150eae26a8c430122173c353819b03461a7c1e042e78b460de41f942e185c20f94172c7d107320e4c6d842e1824612241f982e5065e0b841d58dc685c3048c1f9845d065e1afc2ba837b09120da42438091073236e422f84e70f024d3433f866105c20b9c1e6821685cb0fcc1bd81230912121c24183991b720b9422fc4dd1b820194215804119a10b9609183f308ba0e6463e86bf0aea117c2448369012213542738781269a19fc6e586610b5e4b341728a8918d62bf45ed8c6d0a9252e2241cdc702460fcc2448c85075737fc217842719c6386c02084dd0f02030c0be80f286d3048c1b48485090e1a7c0d1819b09aa1a9c04883ab184e1a7c0d1819b09aa1a9c04883ab0b82170c23785cf090612242a595b107ca1ddc65481a909ce1524a368a890a9a0f143e845498a920af42c6c2b51779152e2e085c30b62135426b832f028a31fc63b80c1081a1e8463c873f14a24ea2241c0910b82120c08787772b6231fc217842b18fa0f14641448389aa02442e1846f0906152404886a709aa47a450a80df147a178c54594b114c915268018a4d05662992241c4d509060af415a90031779120e04885cf0d4e066c0d1869f206d0eae2e1846f0b9e12241d543698122170c091846f0b9e1a9c26a819b03461a7c1f883ef06e20da4a9d83ab890e29c462183ab078351b406d91e915d10eae15a900317910da604883690b6213542c68943128e121c63583990a9615241e0931f1b6a158493a83aa878302441b4839909060f021b4c0910b82170c2d88368890702442e085c30b620e64241458d812217042e185b106d216bc1cc83c109074c7c6b1848309aa135c6da8db9193e03042069195197d120e26a84d704120f4c6da8db91a920304206919519850f0698f8dca86d3135426b8ded1ade37fc060840d0f361e141d58cc3197e3554712412381224f541b486b902461704a19846882471ae4a4185a1012251441b8837b07ca048c29a873900364cea091c09109aa120c9eb8531075a0a540918e2d18810da69ea809107e20fcc1b4837106f2103c1e0829509c253f427481cf099a163214ac2951b7a0e746e3458d89aa29c46058ae91882311406d85af25fa338c62191ef1965120e00d84e9039e0192207c34b0a6a1ce400d8ca2878313841e583ad9b96384c21d842119ca47bc7004375869614c464a4369ab6217042de81b708d1048e14a8123075637b468185af2b650a561cc83971c1d048e8d187690f061e3c70c93fb1a2902461d68369191e16341b483ad052a024409186ad0d56520c3cb8ca72b724f9c27181a7035212cc258837508d60ddc3e183c10906103a653c4c306d11e5e1d6829502461e5c1d682950122048c39c8049081d204635786ad102116361b484d909ae163465386d327aa3142653c3ad191e0da22c6c369075a048c26c84d7194e174c2c684e109d213140d5918318a5163609185d306d2136426b86d10b19329e1b483ad0d5e323e26184e0881f383c21e8ce282a7054c01743c18822103c2528519078200bc0248c8f19551f0e3e18439086a108c6e084a51b711f0e6de842d087e37dc2528e0a8f2f329c70744ab83620f9c25a44618d720fca1b4c3ad09aa) (ReplayFast.packedGroup 6 0x1f943b091390ebd0efe89a842d22550da615782250bfa192436185d506d21d043f587fb04f6506421b867486ef073c09d43698e8a1d349f542e5829e0734263818e852b12e43f8419b89762e6a091c7b70f55024626c82e50246135460a829509ae135409184d905ca3134243809118ae122453d846f0b9e1a9c0cd81a30d3e0da2172c29508de048c04885cf0d4e13640cd81a30d3e135c26182e5090a12442498c1318a229e415e83bf28da18b457880d70fea07340a7818f0eca313c17994ee85cb0a5409180910b9e1a9c26c819b03461a7c1e08489090e0ddc5308c1905ca2b641df80db05760ad45ba8bb90c2a400ca33827f050233345f286d107c90b9626c812309860ddc60382950782121c04892452596053c31586ab096217b422b853505c90dde14a83c1090e130c0488377248a18ac2f685350a6202841ef4377852a0f042438489024602442e786a70d4613640d0819b03461a7c20783eb15ee0ddc53f43eb852a1224261846f024602442e786a709b2066c0d1869f07d60da450943eb852a121c244846f024602442f885cf0d4e1a8c26c81a10336068c34f837715020c143c084bf1496369413f900286ef0fac1bb440f852a0f0424384890986048c04886a709b2066c34f86d10ca64a540d394b702ae115c20785f30a6a14c41728695186a53643c2440f852a0f043689295034e055c22c83e5a4d2117a1e0c12309b2135c4f6437798be306c15e83be852b024414a837709860e7e255853509c613840d386d326860f921bbc091052a14d409186a309b213540d0819b0d3e135c626839f182a173c26684cf18b22bcc1e083eb09d2564c53d86ad0bda17048f94295824602442e786a309b213540d0819b0d3e135c14a8377189a3054618839f099a31642678af3060a0fac9268a7b01ae043c90943c1839e29ec0e683eb15e50e7e26c812309aa305404885cf0d46066c34f95b927ce138453d8af30da61b4462b8c55073e31621bbc2950246024426c84ab0906141428385310a92196c0d381a9039e130c27083e50d5a1aac36984b3081e104423583df06ee30dc6038c3525fa29b21bbc377078115262a4865b8986138a2a4c0910246136437e8ad909ae2bc42e786a70336068c34f81a7039e284c2a491ab1966282c57b847f206d152626b86fd02461364578841109860244241812309b21bf414a8ae5074e015429885070a0a138435584b307820f7a207c4ab024602442e786a309b206840cd869f09ae103a241c6fd0956048c04886a309b206840cd869f09ae120c2a48c130cb62bc237ec4c727cd196e62985cf097e0fac1828a792b2a17c4628947d0eee0acc5e84549812216f42e085bf08d206bc26184b08907120c255c6d1098a1382241c0910bda1b4c647440f9826314c1f58a7887cb12c435584e082af131407d415382ae054a1e0c03f19a50efe06d847f28d90eb691b867482474f54091439f857a0c142a4938d29d5048e09186d1075a0f0430c83bf0d5a024426a85ed0be20e7c26d8483095612142c6900328ce542413f83e5081e308c1fd89da881f135415e878d15162a2417c840e89071f442498796873f048c1d683c1077e13541cf84830fa2018c3cb44838d5a12ac40883e587ca29c21d6c3c109ae13541d68c61183a1524048865b0a6236421d6c12309aa0eb42418c41090a2042241c3ad02461b441e08619077e02442f680910b9e1a9c26a819b03461a7c1cf846f091240dc54443ad878202442e786a709aa066c0d1869f075a11bc244862d0fea1d94241903714c9120e0cd869f06750eb609183c1077e024426a88110906302c32d85350a620eb42a4c0910b9e1a9c0cd869f0b5e152232dc1230da20f0430c83bf0bda0242241c1230da20f0430c83bf09060242255c489021e073ca23813a8783048c1e084d509ae1b4c63143c1877e048c04884d50da61b441e088111886120e1cf85ec8783048c36984d518d612146398c42877f048c35786ad0122173c26a85c30b820f0436986d1095611bc38183bf06e2120c25580910b9e048c2e183c10da61b4423787030912135432d90030b1b163415e82b3149916362c68a648cb7048c36886d3012212ac2e785c3078211bc38184890d4e13540d1869f0c5a1fcc37e865b14ca529c4ed478d89aa2fbc52c8bff0a9a1e346ff842b1c351c0e35686a709aa066c34f84d718ca3074631879b1912135c26a8c1d0f861f42255c1230da21b4c1e080910b861ab42e786a309aa066c34f84d70956319460e8c630e0656e425b879b0eee1f0e159925117ad1e6e26a84d705e60c1417c8afb22ea2fea3bbc67524be53aa381c4d709aa318c60e8a830fa211fc048865b8b9e1a9c0cd869f198112ae09186d10da60f0404885c10d5e1ab41df837108d246ac8f981a9036a138c1f884b709560f1414a44ab8122173c35386a309aa1a7c6218c41188a2f2453882b508fe18b470787ed0b5e542a1e0c0910b82048c35786ab076a0fb425583f0877f2e4c1f9439f812214d414a412382461ddc922870302460f043bb879b0122173c1cf86b5077e139c0d381cf0cb64a8c25885c1240a00ac9eb85350f85196e35384d50336068c34f84d70fa2529454143bf899a1dda1cfc777099a196c09183c10eee1e6c30c809109c2139c0d381ab035a073c1f883f32b62125c1a58373073e)) (q (ReplayFast.packedGroup 6 0x34113c2131c21061699f8df5030a10b470b4185a67e37d4196939b03090036196852b1c2e00346b4933f273637d40c2c42f19b50036684800d233e1c4c293803d044e079a006cd09001a02243548d4f0a4e0d3c01e8079044e079c38c8759045205740c281871b42382416494f884531aa46a78527007a089c0f387170fbe0034044834f00f214ac70b8d4d0cc608a46d082c90cde1c848e28e091bea362c6f24229865a2ec2113c00d01120d3c03c86a91a9e00f4293832d04a2096c6d081850642198c0f6ce2922e100363548d4f0ac6149c19f8145195a00dc0368d09001a057499886e90dda467c38d930f27e607b40f3400d8d52353c6568d090e82368403680370ac6149c19f8c81028a06dc0dc8323035a06cc3a2919f261e4fcc16782d1043607b480592310e361bb404a8d89052200320f6c1d50452089c27e81ed0da91d1619687130fb6079c9c88d4c8e834cb412d919f0e26402a354c6a9007a3422354c2071b420cb469a8de50a56385c29386a9041232b4684870380de158412d900b24621c4c38d91a30dda0ec404a849905fe4c2c3908df48d53081c6d0832d1a6a37941a78cdb04ba1aa404480788d53149c656806f02ce0254376871b03ce3422295c32d085a37d499f8d690d5234242958da10e06353c69a820d1bca07c465647039a1200f42168df5267e35a435485b50a4e0cfc0a281d50ac6079c38984fd0dfb14f4706452b9a1200f42168df5267e35a435485b50b9e149c2be833f028a075435b832d0d620bcc33591cd0d221c4c38b87370fbe50046f28d391a9e158c164852b09fa07ac59446e185224dea354c2631a111a8e112903c8d3f49f41274665a2de203a32dd337151918ae0208d3e8bbb06bc17645858d8e050425e8c7a8acb0bdc90e813f2585152635082d68a7f1964a4b436989fe142c2fa42fd85fa0da2295c5b5059208ba27cc60b0c8113ce77c842f210d07c629481f089df5594ab84411a05a125a095c12b081f071c52043bf818256fa1a2c52303c10cc68638393217d0c363e38c8c8617076c10b42cbaa124c2c14342c18a5e148c84241fd8a4e1484295916a83f74204850842f1de507c601a86f882430efc87c40bf846e0a8a05ec60b2491023e945818a801b00d40ef8713233e4fcc10c85630a521c5c3ef873723161c740ea82dd0db20704362808f03e6003402685490e21023e279853f04621f3405e81a480230cbc191814518fa33e41658251017e365c103821104260c6c18e8d47193a37249ae81211b9a023c6bf856320161c4c8cf81ff0e2e1f7c38c874b0e361bb439b91d90432086c29480350021023e0908dcd017e365c165832d065e358499e827d0cb500462b182cf05a216d414882310022002c05e87f903e2023c0e181bf057d023e04781c9157d048605f8d97040e351c1098dc90ac6084464e935d19f20b2c128900b0e26467c0ff87170fbe1c643a58737028a476410c821b0a5200d418e81d518fa0c8c197827f050635846678d7f059e0b4405c8291046213e42db86d5009a07c40b08121235107c60d287630f9a07c45e192190b0907c636386c3058102fe165825119f2051419680bf1a8e34d410582091b66372464e85610a52402c9ae803524621c6c331866b0dda37342358095199e057417f828126f6103c6bf40bf8596094467c814503aa0cb419780bf0592358499e879d1b6e4d7401a834503e237349cd85c3199e093c0b380bb003200840ef87130e361b5437a804f084a03846d78dbb023a35120f8c0bf059235843ce8cf9006a0cbc196933d1b6e0b2c128852d045a16cc38c87e30e9635fc0f881fb0c4237120fdc5dd058107c667c80bf059235843ce832f065a4cf46db8035045a10c466780c7082236ec0a287132316467c2d9852d068a4d740ea81f109fa07ac0fe41f1828a13c40fc81f12656012c9e28dae817f0cbc19684ef1ac24cf46db834519f21e7401a935d059609440a281d518fa0c8c6bf81df0e261c6c38c919f0dda1d640fd81ff043608642b2862b03d20a6414b86e1017e02d412785c31b9a0c340b181a50f9a0cc4332830a861b0c3404783090cca0724409462b8f3a0b2c6bf832d0d620cbc35d8dc50d3e0a04315469f81120bcc19681ad03660cbc667818b02ce2af2277c2cb04a233e40a2869f1afe0a440f084ed09dd1a7e165825119f2051438987371afe0a449d8800503b10b2e67c8145065a0cbc34f82cb0d46365c12d8b5c8d470b2c67c82070422084c6a38c9d1b92120e987919f0e265642165c69f19f20cb42418c9d006a0b2c12d8d97040e084c6a38dc90a52564438d87170dda1f7c35183210cc63532351c2071a8e33e401a815d2661120e104821109050b2e1978323028a31f467c869f1afe0a440ef8b0516be1c4c8c58737134a2d8c0e480a50b3a1b3435182310016050c05e81f3034a1c2429f876310160b2c58446a3814a0724279864b0b6e07cc35487c9101601343ae87310e122c24166821e8d3f0cb41978d6126524cf4954865b9b7e36da315cdcd0c7618845d945498b6e204a241d3631b2d11ae01981670129117e29493752b211046196832f267a091c1408db708463732207c2911ac10fae1f58f3d223210bc8a843eba92610ec212911087cb14f414885550f9e462c39b81f3001608c20ebc1d700da1b521e0c6c70572) (q (ReplayFast.packedGroup 6 0x218e087886291cb113c48686c30e16227c1958bd1069a0d2c472863129362412582c7bb069a0d2c4728631120a0504227890d0d862f4444f832b0e16135440587070e122424a4d8900921303f41a4834d1952218c46780ff10a91eee1a5834d0c922df2385c89f06920d2c2cc859f07da23f2383c89f014a20c2227c909172624043838905089e20c2383c6d309862c12227c4bd0c8e050426a81c1113e02942ce86c506560d241a5834d239e1004a4d87bb0f6e1c1c385873105fe113c8f083f90e56449a48dc0ff0652493c95b486386920d34244846690a3218c318885091cf0d2c1a688e70c62246a43ac8751952221a5f6c34b069a4c4a383c347069a1efc3da87070ff648ac0b891f510aa035c2e98ffb092a24325ebc60929052f461a4834d0bfa17ec4678ca912012ef611a82869773037c2ed924c9763438c8778427218d12361a4834d021e12342334ba1839e27d25cdc49112312e4e304848729052df647286470c6224125b8c347069a2d725afd155085e3d025aed14d222a10b48af4b0d839e139a582d50125452c069608fe695fb3c04783849b1e052bee9c7880d019e03ea57bc647239e1b0c2e987b529392bce2e9847f295905de0bb828c95e3072c9664ad9860a08b256ac22d15aa4cca12fc25f04ea0c8a12fcad91d7a097c7544ad984ba09dc7bd4ad19dee421421790a4959717a431f4abd85522ae62a286151a3d2aae2a286091a3d115615884548ad315a42b586be9513533ca3b4a8384de099c8764a798b2a164428c4a598636064a527d463142e037c51f4a4d8d9e1902525c5e90a6d13eea6d84fb15a20c1460144fb85ee2c0222ac603020213ec22a4a4181a646aa463c6d329f91f463e888c705620ab45bd4a159f523f0c2178eb4942734d418792dc93e71ae4357864093db55a4ab58faf0a3a3eb24a3cfcd0c423f424a1d40d22c1231e51f82ab14cd1fb655c87ed1dfa10e478647ed887610f486547e3860e2fb23e8cb63149e0adc5df47c79e3a10d478b47c3831203e23cdc5450c120e1a3cbc03706a11e3601b8b7c8f0b3c6421e91228e8b073c2744741a7a60a12390c03b06a11c46290853d11851c0e7c5861f1f1d1bf613f8fda8dc3203480146a9821e1824247846887cb16d412c83e48b171294a84452f8a7a4dba295c5c5083512ce29a85f4867f1704252841a86470c8c130827320ad0c8e786825b1dcd08ae17b921c82e704fc17f81728453140428885f4844f018c4b1418585624a22006c00d1b4208a46848185006a08ac6a7806d06ce342411395911c2108ae00682071b41089e00682131b4106160068da1044e00346d081850453084465641859a1214a40c2832d001a36840ae83210452198c2c590070fc108a619685630ac2353c69a8de4801b0034008822919b608ac0b3816b195a0f44704422b86460bcc35b86b124ce0cfc191822b0452336c179800d00220cb41e88689195a38440198d09042e402c69a871b1bca1bb4378433f8452336c1398d08864708a466d82f3030a0034008832d035a06cc19183d1195a062c0b3822c864708a466d82f3030a0cb40d681b31c12063c0b5822d95562b54a938aca845708a466d8185065a0cbc70b82771a1200e4296822d03ce1c4c38e822b1c2219ac2188b71118e2d9c5868df5267e35a405c85b505920cfa115c22919b6385c13b822d064608aa116c6b705e61ac43488693001a0f3c008422b8452336c1798185065a06b40d99327195908a6684832d030a0cbc9548d69001a0044114822b1c120f3c1e883c51c2232b46f28529006a1c0a115c6b1035a12dc2724229830a0034008804905e606b40d982291bea032407c822b01420642115c00d002208a46fa80c91c2e14b41968185065e4aa46b485b504b60bcc35b86b1079e45b47088691195a19ac5b88035045a1d044638b67161a08ac389871d067f350c6a742299c2e0cb40c2832f255235a412d82f3001a00440db86b70d621aec1ff8469085238241e78e110d2219ac5b88b7f173a0bdc200833f15762e8c69a918e830b06146b4933f1bea08a470484b319b60a042148e16896706146b4933f1bea08a42158e08864700341e9801084530944006801107a232b468483cf078a38440f88de4830b34240c2822906460cfe0068011079e0f4410b432386460cfc01a8cac867f06146d082291a9e0b240068011028a06dc35b81b90d6206b40d983d30d2a362405086e0864706b40c28da10452353c1648251028a06dc0dc81b3096508a61148035041232b2114c32d1a6a37941058e110ac20d0c0c28da104a205140ea85291a7a079c704871b0e3a1bb41148e170b6a1bf438842298a52003400883d1195a01bc235870319b506161098e11040e353c6848251042232b480587170fbe158c8da8e0c801b00347088213045234240c28d69007a14bc0068e111b4214ac191833f04b6079c3898737233e01b416481ff0e42471427a8df51bca08cc2e084a5016a106a295cd09030a35a46d0825b001a384401e8145036e06e40d681b3195a083c6a782c909674ec46c443239c1234240c28d6904b608a401e852f0d6e06cc0f3842708821c6c6fa8cdb0dda4c2c9c284b31a72353a114cd091c2e08a46d0800d1c220c8c19fc20b1a9d0c8e01e822d087e3824389919f030a35a40068e11059247141e58de48453) (ReplayFast.packedGroup 6 0xd241a685fb0bfa21d22ddc0a114b116161828584818316ec060448d835e04ea204c39d21f90dbe1b7840900c61232276c1cf080512361b7840908e211ccaca891e8813102423a847110ad1026237890086df0dbc204440b8d5a13a2204c46f0a2a1414289850d0812217423e8901122d1026031891708f6565449e4407860a4adc94892ce880b133c44844038da213a21d9cd3316110dbe23794830d5a0d241a6943308cd0d960e1814102e10d8e32386c70ce90d8696092ea86bf182c1524233a316227a060c0c1059208cc39491c486bb0534174433d87160cf2107c20f091a0e2c1a4833d873244ca107c72f067a0d1c1a4834b069a43e4882910b1f521f0c107840906ba3a344648911009e3ff21aec34d068e442c10784070e5e3ea43e181d30696441419e83d5223214a42b088bb1a5d083e36f872f068e3ea43e181d3069a442c1a59105069243e4246802d067a083c88c85290ac20d7c1b08003006a3a348b688bb06c61c3c3cf8789081a0d741d943638b6616ec1b14361868e12347d4820f223214a436f872f0f860cf41a490f9069644141a6910b06be1584016836103ce002403787131d1a45b445d88b7117e16cc1b1d0590502446a1afc5610a52003c002840b03ce22dc389835f23460eca107c72f068e3ea43e1834d22160d2c882834921f2083c1ea8e8d006a0d8c27684f109ea079c38987750f32103400583e306dd0d8e1a38fa90e5e1b7c1ea8e8d006a23ac3e181d3069a442c1a59105069243e4246833d06c2030420590592742446c29681e70e26468c27e835f0765083e39788eb068e3ea43e181d3069a442c1a59105069243e4246833d06c60d741b284050806083c1d9878911fa1c3a107c3470696441419e84ed0ace244410746df8e5e0d1c7d487c303a60d34885834b220a0d2487c848d067a53b478a80bb10e2446447586df06c213b427a81e70e261e6448686d48dbf1454397887b068e21c488c934d17ae0d34885848d093210041a68347221624e41fd883886c3074c36f836106ba004c36a87a10e262b6236fc1d3076623943c5878706ca1c7436f8ad999421032475c34706962b6488248e580261e2c1d9487190f60d1c7d494ed0e5e1f0c1a591050a2a141429481e70e2e1f7c43885ed0cc64682438c48d0e5e0d1c1a490f9069644141a6910b1f521f0ca76887b10e20cf45eb85e7117622dc2dd8403080e41644a0893504fe18c486188e511d522ee1a3834921f214ec88b48718a2a141419e8347069a17cc6b38bd707d622ec1b18403116d1f0e1a382510f863c5443d887104e61a3486147c384a20d1c3e190c304ce420256cc07300de083a56ac393222d24460e9803500de49b2472c2f9089d23261a388fc841f083c74648b783a614a42b092e103cd1cbe2468347116e23247d4834711fa0d341a3910b0712009400e80650852446c2158f150e5e4164472917e8e5f141439780bd0e4923961a3834921f209540f08713231623947fe420f841e409a486c365081922fe0e9834d068e442c1a59105067a16ec06084fd0daa15842b3806f117d2396027854103e60a3c148872520b1232624688b706920d34213912b071e453a45fd0271d1a083c88c48b7891a0d1c1a4911522620e3c8ae48718a2a1414438474f95b22b52246c48d11ca1d3c18f85150a0a17d4016801d012e03dc43d474f91ca14540168505003a03e43a788718bea21ea3a7c8e5091a007401680f912221a3443d44d3a082098c858448d921a23941a3848d21864fec3b9876d0e3a1f7c269834b21b20d1c86185150a0a17d433194010b2e43aa269c347218635c4876826f20e1123648688e5091a22dc3a7826704ea09cc26993fb0eda1f7c438827304ea14540168505003a03e42fa8f3e90e300b400e834b0cc603e479f8f290d12500479e474f8a2a00b42828347003a0d34438874f0b2e22fc07c94ed10f60fac2f9852917ae079c45d871b08021dc49fd910a90e3232443848b7891a239445b8871122223264648305089d24461a3834b0f7522de48682672382134e1a39080891b24342468347069a442c9fd87730e3a35c413390a0891b24344728515005a141400e8707122222dc26584d3117e17d4200887b1176123407b491184ce09d428a850509a617d48584707868e0d2c38348e591ca094492c890d868e0d241a58fbd1f6a0f8c1d3891512130fb41f786af120b06ac2744901868e0d241d348fd8a46445a472c3471f520d2487c8251089e445c8408ffd0a76148c0f087130e2a462c8cc917d113d177611a82a505461acc2ee47c3805a00743e148e18da6495a467c34706960d34882842d2279227e2a0952c90f70d1c1a68ffb2236215679f842f22a520c631d86b30d21201e4708ca912811d3e2648bec889f113c488834706961d3c3ddc59707ad1d3e22784cd12211c2e2379588889f113c43d8709868e0d2c267870781420f62227c44f038220c2227c8e5089e243436187bb0e16227c1958bd111fa201c3a792eb0446202c09f870706960d343848909120204040838855119e2c1448284c3095a1acc9284b05913e0cac227890d17a21b0c3dd870b11fa202c472813f0e0e1c245828909058e057433184bd298d2c16484890111ca0bfc227890d27aa241457bc4bd15ed23f626a84d9120a4f5447e48e5960a06fc42a88e51202)))) (q (q (ReplayFast.packedGroup 6 0x1d0c38280db02de02242cb8217063a225c15b827b054622623a4c1db0afa028410b467b83ba3b5c1318eaa8a931524150432383ba0c8c7d0420f82b2083a33cc67b0d3619e2397c6350c6e1afa394d0452092187c820470b888210bc85147098a7a148c2aa46398d721abc31c47078c0e151a36fcffb0fee1c2c42a46318d8e4e1c19a4515840e0bc2289c43908464432286c4350866107c889436f85fe2dfa107c1dd03b6197c178402d838607044174025803a06d405580ad0c5604ea00ec50d06de083c0168025003a1254032450d86de083c248802c8a0b071c8ef885e889f1254227449b8c0621d2227c4cd11c110163a48714869b1b4c248864086970c940a08ca48693182c15443478bae0ae4a8e402d8f7600b2090c401014f114c0ce91c6805b145428285ed014e10143d0849b0e121c1c3c9834b098600b41f1838b0e5e22ec03180a7080a0d1c445895102421e221a3c5150a0a1014289850d08022504443885d02434bf4227402d885e0dbc0168347003a0d241a6812118b63c921a5c4050c621b0c24d83490f26145428285ed069a44bc1c587a107c6380c1b791530e121c1c053834b0e5e1b7c24988e7122a21fc48b83ed0bf61664a4d46df869a00b400e80f31e6e00ec20286c3069244bc1c583e31c0612dc05383470696130c39486470dbe127c3da87fb2b5a15f48ee83db0ed2468c694820920651ca644580db0f111b7e361809106920d2c0a086471106212436f888707da4b942cc8d308c63126c1a487930a2a14142f6834d225e0e2c3d083e30e12029c202834b11ee2254491863112a2050439447938e12126c28a85050bda10141b7802d068e00741a4834d0ba610b4222879312460e2c0908c5b1e3d1e4e38484050ba622541a6834b014e23dc31889510282126c222842d0f42145428285ed06de00b41a3801d06921ca41f188430f3e0482394c89501220d241a5872f126225041f783ed115e211c05186af065607048ff886b0e524dc2383c70909361e8428a85050bda1c1c1f1838b0a2a14142f680a7080a0dbc0168347003a0d3439787931072109c5b8921701e6124c49188e72b52245a41cc36f005a00741a6915722a6110479b80f30926248c25f887e8f27145428285ed080a0dbc016801d069a174c21f842d088a248c5b8879f1e611c1e1a4834d0e0e10fc216912c8e0f0d241a6912f084e44da24dc49b099e1c1c24dc7a10a2a14142f68405068e0d241a5834d10721e4c41e849b0ba62254a5d84bb221a43ec20083e31192250224dc347069a447c889849b111612fca5d483d8a2a14142f680a7080a0d1c47b88ef0ba612e488f47938a2a14142f680a7080a0d1c1a4834b069a18c43c988f711d2174c90148398a2a14142f6840506de00b41a3801d069a20e4889910b0ba62254423895907f6248c24980f310d6036c789483986de0d1c28a85050bda21c488d834b0692480c0538405005a0074261872f10721004445883d12720fec473849301e6216c3c4483986de0d1c88d8515005a1414289850d003a221c41c893907f6245c24980f310ba216e06d8f1c8e5f0d241a5834d089230bc431872f1262220ca60885a90e31e8428a85050bda029c202802d003a0d241a5834d0ba610c447b863112a210044a08c2f10c624c407988708f43145428285ed014e10140168347003a0d2c1a688cf220644242e98429086223dc43d8f110c6225442008941099e1e82467c5150a0a17b41a6834b11aa4504213887b099e233a46ac8cf0a2a14142f6843f099e21ea467c40506de00b400e834906960d3446a85d3119e10b422291271e4e0e2c07984931245235628a85050bda029c1b7802d003a0d241a5834d228244a48a2842f07163cb40798863092622ee48b840111cd21ee1a3834b069a441c89f842d228d1e7e24980f28ceb17f4159862c814f1c2420286750d86029c1b786df089e0be43cf8849057a071ca1094948f3f029c28a85050f7617b433a84050ba60d1c3cf836f10f6124c43f834922011e7e016801d01e60dbc09b820e8e1f21d409182948ceb029c3dd87091129029e20287bb0cea1c3c05386c912b11c3e1a5834d0c8a19344a884c30959029e20283270f7619d446a870f06920d2c1a680a712624f544578959185e1e7c4a8859d11762502053c7bb0cea25643dd8675108e136420287bb0cea1c3c193859b027e070405388130e5221ac1fa8063124523561a5834d096e12ec46a89508ceb12fc33a48d5a54612b40d386ab09cd19d628a85050f7617b420282ff0ba605741638347069a2354873832105fe174c36186490cea1fec3a692eb04460a2246ac649080a1b0c17f85d30cea200c38280d7244a113a464cc2f126122fe2fd88bba9321fc2448c1c72a81152e36587f10a961efa3ddc347069613343dd487588025192438c3e3068e0d24792842d1e1d210e1a4834b069a3c9c1f18f1e8f43218c079440590e21014261894d099a257432384b7068e0d2c42181c10f420f6c2be8cdd089d1e864388405098625340a084cd12ba1e8425b80892606113a438c34706960f5c42bc21507b11c3e1a4834d0bf61c3a428d387248d201e18787c3846a0a123d0c6c50d8625523cfc4d709aa24d23c4c34b069a21423c3c2ff24451cbe1a4834d11aa32a4493472986920d3408080ff100d1c3e2fe88068dbf) (ReplayFast.packedGroup 6 0x23143dd916e8433212c0ee900301660c2c19581db10aa23144ab884511be167436681c9055655043b1875d10f608643e482f50c8a0bac47a48559096077480180b30a2e141c20388550386491c3b1875d0e5a05d4110421986160cac0ee81db055640f47f19015053608640d2422186160cac0ee882911622304052859d034a088414d829720792156059884b080e1b1c0ee9003061621548b78829116223044378b090b3a13443ae887b260e22ca203c303080d215605987ba909702cc28b81dd0a0e0eae45a81758bea45ba059c30b0656077401581db00360a1414380b302ea243c417890711c602942ce86c5041e0bac174885b09a2240c9858645027a233443c84d5005a497447f80f30d520eaa0bac0b303ba0a1c142830b02ea212c43f859d0d9a07740ed93f905d204f41758645050e0a14107930b10b60944185832b0056006c07983ab10ba1aa442a888303860c14422893f014a4972441c30b0656209444280a50392497243fc88d060a255a43dc75d0e5a1d8c19580a503921fa443ac29f0349215626b84d51265212e06b81dd09a203ac41688f1109e0eac0e4835f11960ac407f95410ec21bec092417583ba0a1c42580b303ba0a1c2e7828501ae05d44ab884511ea224c3668b09041e1d8c4a7870509760d920bac2cd0ec61d7c38287e710ea12fc0ed867910aa05d243ac877111a083c9688888859b1b1c5849247104902ce0ee8285050e0c2c19580b3121e255c42286cd014a07241668b090ec621d4449813f01220fec0d2892101fa018c151886901fe237a43ac0b3108a255c48786cd03ba0a1414382cd16121d8437d81c901ae03ac43483ab06be237c436c0ff05620492166c90f03920c2c05282c7065607749fc80eb10d20eac1af88df01fe0ac495d954105920b343b18d5b034902ce16381dd050e02cc42593f8816702cc48386c50c92077414385cf050a035c4368879005a04fc926486d83ba0a1c425c3ab100b073426788708167077414385cf050a035c36382f910da02cc402876516120ce441281c701d6208a059c1dd050a035c14385cf10da0be4363864903b619cc2be8217014220940e4808906160be43638825014a02ca16cc2d710960b62438c6d309cd21b617c86c70c92076c0e19247027e1d8c3af87050fce05bc42a86728d470aac35145ef8a2e077428382510bdd101e20384d110d921760ee88b111be0a14075885c90db0c0c182886e90d707741af4863806e4cc242ec8cd060a21ca42dc1dd03b60bac17486b3289921562be88518112085a425c1f90ff1212607e82a2908f17cc34b48438bf24c1a41ecebb04ae3de241cc2cf05a30b4414d829d1025209e2fc82a68fcb20bc41682f710491e7e0e495408f1320fc4178825108a2104416921d097e497ca3d4157a40a055a3a4c4c307851c3e1fb83fb1255127e24892ee880f22d446282f911650cde17c8b088247048c3f843238c061c3a185c32306161e7c436430b86460c2c0ee8337063a0a1a19bc89701be227444b8301038622a43668749066e1d743a683230cee226c09f849f05ae1914203467783ba076c18b9206893f227444b8301038622a43668749066e1d8c382832303ba489411284b711321b4420386b3054e03f40d4810d09ca212c237948e880f227444b8301038622a43668749066e1d8c3829225080e12dc191830b0da2084c3474407896e0c8c185959a86470c2c454889d115a19dc43681c3060a1f9444b87890ec61d74382874d080e229c107889b06424bac41380d704ca0c8a203c89d03861e243af87e70ec61d6c38287610e8e1d241828141097a191c3d091fb080e05c424f88ab109609941ff80bd0d52226495088a4904f227491284bd114e4f5445183f9104d1f9633b886d115a0c2c0ee828705120c3c44d813f01ae227418281c3097e34da33bc30b03ba19dc3a49507112d1d2644e82b705720aac42588ab017a226233bc8ad115219dc44b874904221f943af87e7115a19dc268889b1152225c324889d05f200ac00d81cd0bb64b448fa88a7096e053c0c6809701ed1f96456889d09a2226c17c938911511d2644e84d111360be49c4874909a2226c324889d05f21b343af87e70bb619ca33bc4d11136192444e82f9061622a436681dd06361d2414580eb1096071c3f2875f0fce19dc25c88a70fef028494c430b913a0c2c45687f7060a0be443684d111351fde454830b0f7622b42e7889d0d9a1fdc43684d10636226c3a486490ce620143b29389113a077414280eb10960eac158835f11311fde18588ad0b9e227441c88a70fee1e8241cc89d11520c2c45685cf0d9a083c44d8649097e21423fbc8050eca491a3ddc5170a0e17d23d0c4bd06c51e2644e830303ba1f9496782ab1096486c44c44d183ba076c18a835c861722a43c4879f10da0c2c18e868d0d0e225c44e86cd09ca11bc3d084d110951e8628b850713ea17ca268d2ff11390c2e3cf88a9104e21b444e84d10d9a2c243b1870503ba076c903889b027e070c2cb830b011205bc06d92ed10951e7e18f87938b2e028418544d18b9e22740ee81db05e6481c44d82f505ee225c43685e71156134442580eb0509134644e82bd08fe209ca8e9211114a1534268848511411e260ee81db034e56bc44d81a9037a173c44e88a9039e0734425886d027e0bdc11587610ec6)) (q (ReplayFast.packedGroup 6 0x229e2e9869291472284497802d05e6228c49686d3092222968f484e1110212dc26180db06ca24a2451c2bd03ba53c42e989250cea400c46948a1a5da246494a8b9b10b211bc24281bd125a23ec9bf8924913b11e42fd82bb2831167e1078677129d136641f888d03820c2c2cf84d9005a0bcc19581dd0d8e0b343b1875d198a1f2407e85f910f60a9c46d405980b24f8a44dc1590cbe0c3ca504899815a00ba44bc141238e46fca18460d88ca4a9c306824a912b1ae4357863a9117099c0f046dd83a61b722acc0dd056e11d408094490665155e024931489d715642758556910f150c91d46d59a1a1b52091c1230935220e15c95332611007600e8a1290ff007453c462b803a18aa32bc01d0cad054e00e8152811f0074047485d803a4a2a302c01d0c09216e00e924090ab0074ade484f803a4a32425c01d29bd212600e93d6908f007496f40e3803a038a421c01d23ad065600e81948c9f00743274839803a4612085c01d0215045e00e8116805f00740174519803a146240bc1cf13ed20562a692f68a931d843ae87470e9a15223fcc02d0cee0c7c43b47e583ba1fe446647a187321e5a3c9c1dd24351c7e0e39580866f1b1c19b4693860a1e82289c4350a25097e179825e8ce7122ca9a44078d96101a325c2831d9118b629193c6817f044405f44fd890e32ca255c329282d127625e9470880f0af49dd43ab837e48aa14dc2b9283d0886365947e83ef1b1c0fb421b8d8e51ea0b7c43d2aed03ee17a95268167070ca5a402d805a1e4c059402d805a209418580a5043605bc07d81dd03b602cc903802d10ee0cac1108879111a21cc0e4859d0d9a48643ae80910e5a478441c87e8843705bc12880fb005a205c0ee81db0166481c43b830b065607446af90111ed23f7c82981f90a46086c29e81e10e26088427e8879111a2094439864b0bfe0724366930082df00b441280b30a2e141c44683fb10fa165c26692d5108d03ee0ee81db0166481c016887701f621bc17a887881f700b4412888d1606018c1fd887c805b03ec41f81dd03b602cc903882d027e1f94417802d04561d8c382829b298a035c203816e853703ec0ee81db0166481c3f2882901be055c76c8ead04aa54420abc02b003603e207dc30b0756210c0e080a5016607740ed9207065603ec801829b02ae23c449b813f09ae113c372875d0939055e0ee90030616070405280b303b6481c1958517005648643ae8091089e1b9409e813f02ae23b2227c1dd10910a6e0ee80fb06160eac42181c1014a0cac26a8141089e0a6c90c444f861602940ee844f093b2c24365835f12a5113e0ee84d506160cac14dc6730ec503ee18583ab1086070405281dd03b602cc903832b089e03ec26a8141093a23c446d89530c9a1b2c15985fd16121d8ca9b81a505363f8a24ec14109aa126418581c1014a07740ed80b3240e0cac28b802b0b3a1b3490c87630eba069439687e9102a12ac465887b05361f24828849d08364132255c30b0b3a48643ae872d0fd247843a686cd09aa029405986d1065619347f387c905a223742fd83fb11ae138424288d081f7113c1d58843016612ac04884cd0616070442192190eba1b342ce80b30da20cac07d894b11b217f43e4864524cd03ee05986d10a2e0774283801b0ca61a8c34984e7034e073c07d94e92b1e17ca255c0b30da2236c4a989450d960acc2fe8653098a2c2434987610b9e1fbc316846f0955113e38f844e902b1334059444f875602cc351844f128a212c2668696889f0eac40a813f0122113a425c0b30bce205409f81c109aa113c46d8ba91181205605986a303ba076c90388f111da13540a0844e8d471b44937444f8382210c18592190ec6113c052832b034a212c351444f889e02ca351c30b0b3a070442192190eba1cb43f480a5043e1d9436681dd03b602cc903866306560744427884d102a07e443d81eb05a2202c7b490550c961a8a425c0b301fe040446b848712310eae42181c10616029405986d103ba076c90382cf120e0eac10a84cd0d2e1a5494286450ca6240c26a942f119a212c485844f0bce214c45a84bb1235212e48184d506161674195851700561b242fe941724ba204c42988ff01fa1224a1d43ab8166076c1d5484381664bb40ee81db0166481c581884284430774015801b0441210e42188e3060222ca421c2f705f622d23fcd21b10a51c7e2cb80b28d4714a438f440781120eae2cb8216859f238c09f887884430a1490d80f2843312f495b4175919621ac47940b38a2e077428380b302ea0eaa0cbc6450c8e1924a1141758432065c059830b03ba076c363840702ea20a445c88c103922c2426b859d0ec61d743968221027a0b3c17482a5108622ca110c30b1052029419581dd044219ce42481a482eb02cc28b81dd0a0e05d22f7c74d0b3a192416b930703f219cc2c087f88433065c059830b065607740ed890f118a255c422893f0bde02940e484d706be237c15581072a821d843b18747034a533409e82e911e9065e05981dd03b6400c4258855043204f41748197118a237c47a82f50d45065e0ee80b32006212c42a8219032e145c28386c7080e0ce43ae8175059f1cb40ee81db027a0ba4185832b105222c446088b323c2167432482cf0f921fa414c903c90ab077442a84071abe349c6be8cf505220954458485583ba) (q (ReplayFast.packedGroup 6 0x255c3b0875d044a19243a3874d2a6e0b5416b86a50c0246f40f4807081ef09e476b402b82ea006c3c48251061600b40ee8213042200ac16380f70d361b3436288cd121e089418f82cf10f2055c16d80df1dca38c47738ea90a4a062207bc02b005a0c2c10882130b3a03dc0ba841d00361e2426c8143119a0894163802d03420c7c36782cf10f2065c0e089030c9a068a0d0c225058e09440168321121e19240d081a3028e113c48141a38616029401682f306560b5c3a887550ea61d5c3a387310fd207ac0d186a7054107ae43a880a8343071404b8852828700ac163802d06160844109859d01ee05d420e801b014a1e2412884d905e60cac0e49389257646f43b1875d0ebe1d343f3814303420c840f5881911be192422788d909aa051c0d29307009a0b642ec85ee83d700b401582c704a21e2400d841d02ea03dc185821305e64e243ae874d0286068419087610e8e16748de92bb0422136411281eb03d24aac227894f103a0a7a227c4cb10650a7e324807105ad068601682f3063e1b3c43992ab032e22220a1c41d005a0bcc9c4875d0e9a1d8c382801b03920b1c10981750f1209440ae83210d9e050c0cb92b911b1050e09f802d05e6089416b86450d1e12dc8f1402b805a084c07b841d00361e24179802b062e1fe436788e32712050c47681978ca650920a1c7630e0a070401682f3257100ae18580f702ea107400d80a50f1200b4179832b0056243c46f88f503924e24268859f0ec6224c26a8141034a03fc0838869028624fa015c0f704a200b40158805064100ae07b8175083a006c26c83e103ba076c10784d1053e065c09e82f10c8a1ad40158903028221e2015c1a10d8a0c2c2ce802d05e60cac28b802b27121d743e48603089e24cc20d84fc889f050444283fb0ce621f214fc02d05e60c2c46688d910e64e2424592ba832f134410786c501ee107400d8789005a0bcc14f819710f207045dc429f8616167401682f327120a7c353887a853f00b417993890eba1d8c04881c90d8a0c2c2ce80a5065606943e480ff020e191c499886102871824247863c81ef05d420e80f7003600b4179830b0656254c46e859d02860a7c479820f1296135448586770d9a4e244ad875d10f6505214fc14302ea03dc46e8953083a006c26c82250616167401682f30426084448586cd271246f43ae85490e9a068c14f92ab260e252c4ad82d3876a13241ee414381ee254c0ba841d00361e240a141f98dd24cc20a1c30b0b3a2374410802d05e608444859389257646f43b081eb03d21d1c03888f3041e13444a58141111d01c6038819d061607740e88225028607e415090491ece39742ff852d006a466a0bac41d01ee0c2c00d80a509b20f8401682f306560774801886b02ea254c49d890b0b3a135c0e486cd27124aec3b1875d089e069416987c90bf249242ac886682eb0a3c01682f3061621ac0ba89531216083c268867727124aec4a5888f12b6122e3b184bd0282191c3ad928e883b03dc0ee841d06be486c43382b71215107620e82ad056e233220ec01b0916018c33d841d07f623e233dc9070556236a245c8530556213220ec2ab0e1d03de07b82b9055e0aec3f240f78bae03da0fbc263208e39740c4ce292b2103de3c48023005a3e3c1098211217a39cc2b195910e2e1f7c8da90ba804707740ed900f1eb2098c810401b83ba006c42080231056400c152921b106e17e441184790576062441a4023804620ec41f801b10821b24185859d005a0bcc15785fd25c620b401682f309a219dc4178825108a175432384bd0c61008e00d88410f120774107882d01ee008c90d882b055e08948248f6704f204dc33d402380362104107882d01ee11bc0ee882300460aec4158835054a17e40c4c02d063e20bc0fb884481ef1e240ee80f71046008c15d882b200620dc23c943881ef1e240ee921b10560abc112872880371e24435882b0036083c4168023092a18fa011c2250f1200b40ee8823055a20d48248f6704f219ec109831f0312411c42286692085006e42c849510b221ac415878904a2145c01585070036208c15680230916107407b931d09dd008e011801b00c921663c4863e906b20943c482510056006c41180f101b219ec77d421982820862419c3b507b91eee25e88968f1300b4011801b0f121eec346959525aa01923ddc2510f751e2612885170a0e17ca387c82b07f6234226cc4d90f12241a26cc4d910661e240e4870f123a20d4446802d05e6037c42c84cd0986255c4a286c70bb6127242cc01b005620d412880f9111a00b417985170a0e205c4328559126e121448c89570bea49aa41ac02d05e60734267809709c621942428559126d13663c488c10f1200b4495890706360c74187888d12ae23c4324813f09b120ce41f878990b220d41fa88330f1221149768919252a2e6c411846f090a06f4420882f26fe20da3c4c02d05e620bc3c488410da61244aca88c709c2208c41282cd096e130c06d876310761c141b247898c3220bc2e98789104a025c267882327ce071c15e847f090a53c441b4789905e1b14331802d05e6057492387890ebe083c3f392d1107521661fd83f91226228449786c511f62284497802d05e6072458487610ec61d7c3f787050fce220442c88a308de11fc49686d31149220604b88172b2a2204261892d1252) (ReplayFast.packedGroup 6 0xcf456a90f888130e5c1c884088e7f1cfc40d88c5807a3912461c03b1c5d23061cb91b28c2318442a348bd865a06ea45dc03d0e2122e612885f0916b13fc28585ec91673e540398f928acf3fb4848909d00e7159c03983e3233a4eca061c10b005e030c09d48b18206286a34cc699113d22be4578a7514920acc52f411b8c12046a457d35f05620af45e648ad94ee297c508858514e122ae0248a00915310c487b48a587be130c9c948a3876e15ea450c2b31621225e30a884a9127290480148858d662212447d0391a524522446c729281122262c68c24910b15ec4154881a7ee516c7db487d8b26163c415487b8b8a48121dcc3b907e11b8637091aa90f33a743108e9e8f0317f43c04877a896105243ac523235109967c78f6704ca3aaa439c50b240920a67c688291df121be7c083e31f05006e393801a90d311042228fd690cf110416b486585ae111490b456b8ad6196428c4861a502184428c43e5a236420482c911707ca3ff242cc9a912c60ac44d24853873a3eb211fc10b047d1e263c48c2c909b4b644a14845885e111474d484181a2481241fce371c7a10b471c483b9cd6187c7374837906e11042219088906f420c22290b6906b10fc77a4833887a18848ae482f887610f421b911e905b3bd485b8431214520ae309860f0a3115d62ba86be90530984823482780e20a22412c23b051117fe31585fe90472edc1578c0e8fcb1f9441190f30c4643a2411c6210c4e43b2410c1cb0315207e58c82b1145d20761cc9068903700dc39f4331ab0a0cc240cd3c30fa51ffe964813a8ff3181431d47e5a0f241d430f907087cb188428f83e48fab270c15889dc8f17182c31d478997860ad453546e98dd23a023abd0bd216a110c77c47558d661aac31d4753847600ba3a8d07904f23ba2122c2450a311d1e7ca83e31f251cfe29088c28e5304cc09c81ba8e1f09c47d046e98c423a12353cb2b144a0af459f46a590ba06ea34dc0c7005d19ee028945c8cef19dc4b180df12bd19de06d80dd12f519ce4dd89e90566275232dc2b3101d1836043802e895b195c256460184da09c47e845ffa67a0a221b3c36703bd17be99b94530cb5176660c82b117a916ce8fc95908b3f0f147774559ab221b5c20b45498ac2117a292c08300fe46ba28acc0707f2303226cd27d04950f0e2ba83c289af19bc2c444d18ac20d0c29285b323a2474a265c26104da4102264c15509570544017448fa33213aa245c4e309c206a497c444f865e04340dd441da56a48e48e343bf897e0b4218fc1cf021e546a185c3e307f90b6e816841885b305e40dd42d785ae0b6479b843f1e250b6621384291e390b5eaa28f4285ab02040dd419983860adc0cc42d38a520782168c6c328f10b3e0e182f70faa4892166c03500663aaa150c5af0db10a7e108828c853b1c548cc936a8467142c2f94225818e0692107c38f238107de00a929c83d72594155896883d3031c12881a483a3010403193b4834b010407c41a38522227a0d0c2330e25062602080f082eb145419041738896190a0abc3932779044e0898aee828700e469241218142064a089d4e715ad040e9a78a0d05f2283a05bc8030eb620043d6812080e317a42f085188057093c125827f26f9006e306811308cd004e00d802d002600ac422831d105100ae00984d9005a01c418d830f063a00ac47a889312ae04fc0e4830b014a00b4179832b03ba1674366921d0ec61d74396874d0fd247849ea894f09aa3f9c32681a505a21f2407e882711bd01c600d80130616029426c802d05e6231418f8317116a21bc45981c911821674366921d0ec61d743b2872d0b2e1fa4108807105a622f2038c64d00e100ae016831d121d004e00d802d05e607740098829107e20bc18d830f104a0b3441681c30ec61d7c324813f0e0a1f9c01591f5016e05c2015c4d9097a4f5441d4013803613641f0802d05e600ac18d830f0026241c44688f10392040c9ea894482071b1c19c875f0fce1d8c3ad8649097a161491f92630ffe474c8c88188802700b426c801b00560c3c18d83e105e60c2c009887711c648743b1875d0eb61cb49ea91e1028623b2009c6c50616167401684d9003600ac187831b014a0f84179832b03ba19240ab8013039248643b1875d0eca1cb43f48103111213540a381a50f9207ac07e85f9054e21ca081c4bf039200b41799219027e1d7c3f386490d8a07741d991f5016f035c2e78288809b024425540138d8a0c2c052802d05e60cac0ee81d1103621e416789030382135425e81750e0a1d6c0d281730f0e48fc8e380b7011602340c4878b0e7e1c7400981df009a040c1df8f48831334a46c1918082eb1924362830b0b3a0cac39987550f9a1fa497585f9053a52f20abd3d509b100ae18580a507c200b417988c1116a167436281c924321d8c3ae87650eb61cb48f087e900560c54459864900e24f5445e407186160cac0ee84d5028e1f240d281eb0bf203f415388b08057198c016832110de0b1c107872b247e22f2011ce451ce6098c72e401b803600ac038888d038205d446d841d0f1213641f0802d05e60774483821304220ccc3b1875d0eb61d340118157044a4bac8248f670a5a07da0abc8f1041e19dc4a2895702871cac91f407182ea00ac46d881f083a006c3c4802d05e60c2c4838211062a0c7c0e4833311e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38dc2158e8a984b53845ee860318cd10b6576847315cd060e7e1842d1fa105f60c1817d03752d7617c86308f8f10e42108e0484bf03d428687ed101a097c3e34a65820611fc4a14a6390720a9a52ac4570b89248e4f58c4907f230da289cfa12382432a286c50d0a2523a64748c1090c33e6c92c90c48a1b1434430843f1849218628689232235172608784690d5a2182175d37d2a120baa289cb5d0a26447c210915685d70bac17485c92879291e5238a5514ca048c53148618d661ae4430480daa124df440640c19f863d7c7de80c11ee51c8e391889e984f00441cb800c984b10a48854bf9810a0b8c10242bb960e2cd415d8a228b0f2fe42c34c2184a6099c6774c1daafa487c799842d1e31195e2b08bb8896b195c25a4c1baa2630b241fc83f108b2114abf8e94983302dcad6415b927e007c010815a982b2b041598aec960b188c3138ea295a7483c5698b04982720ac92448239046304a16ac07d05a9304e4078b6196c20acc5b94b05a41e2c125d5c5890dae0b4a304c60920550ad615a8baa83d707ac42c4c07892e40b445748f3a63223cc52f82ad176d300e340872e84b733c412d8d5897ff304453b82b1179d2fee2b18bb891f32feca6c88f9101d239ea82952f12fd20de18088e6906b20dc77588351df52b864f482bd12d5282e5058abf141e0ad45704bfba9ee303a5fcd1c306a123560da88d497df1fac31444f389e6429a5f6d08324b23e225ebcf7d24b241a23a9d57b0ea60baa5eac09d0132216a5e8d01520da3f8c039906a977314a49ba81e68b8b171420a4ba99ed609647d84b93840654525c1d03f1efe098c8444ad384061462535c28726aa0a32371c5290dc5152e17b854a94bb42048e08f86916341a48e08f7c8207040c4588a6b05ee29724a1cad312852df684d861f213d2dc614191ec94f30b1420281e694d329e45344ad995b23bac21e908896d316bc275438190560aa21bfd02d06fe0e042a282a8960b49c428c4b0380f60f0a3e0c0150f812bce41582a495b310e421d8efa85b70b6c99e4ad590ca093a0adc15b00b120ee41d8e72950742f47c6827904c63be4a07904694f32a0c7cc826b1fa11d463a88f7c94d33e1c83882752161296642483ec9287250c5f582ff18590c061808c11060e2b5a520c14524b233b467e80731a0124ce978893289530f7c1ed84a907850c06181830115dd24fe49f8384942756341cb9172941b4c145c18b8a914b22941ed49f7a1d616bc87448b39eb622cc7a649f5aac6557a4aec423087a3aca4adc95b22b210947a2495b884610f4799495988ea319a4abc95708e611d45344957984211fc53149559f863ad42188fd092a7254c92c90bf21823fbc039902292a73e4c7ad8f911e9a24447ca4951860a2fe24a7c5af1f5925367d88fa908463e9a4a5d059221644140609026928b3ab421d8f9092872b4c5704941924e079a49fd1e7110d24f61b983b70a31244e0d7891292770f4427348858d722212478c4ff244d219e12694af27b9045e08b8469074611b2432c0cb11e10b5e43282d70886219a49cc6d30da217c227cc6d309f124de77b8f8b04c2411249ac52324f245c245ed4e50b86033c06588bd049124ce9f483209257545c495481b8a76206a31dc6cf0c7515d62fa94af2b6115c62b8857492630f0c9f295ba87170e2c791492fa3261c223c6c78d0f2d24b615e94aa9257036424e4927807a249a306c85d0c19211e3058846894b1294ad24929a22e3cec2229162918700dc4614927806a00e471b49259a6a16c49c947498e920f7a491c42722a52486291809290d30c145f147c78f8e496475b88691d7908060ed80d3267a0804017491f90920fca48ec6b30d6a151a48dc82b10b5183e152860f0bd9245ea7980331c99245613a9258922706a40c542a18a3a0a821a3c473068d02de25c80b6804b06ac012434b83860d2a483c6c3120d1dee03a877a811f00b40474901838e2402488c38b00e523be2948d4c8ceb1b2c33a402b8b8600aa40ac6c91029238e32c88ee8b97172c47141118222492a487c50308352436030805d1217004c01743b383820eca170c1bf05c10d2e26a834a920f0ad45794903860e2ee23bdc01f0ef5240623994f091ff0544ad5484f83ba213a423d42f108d050e29e8142905f09cc13a8efa848b054412247c791fe20bc3e348ffa22a446c2218f1491fb23f4775842520fd1d263a483da91fb108421d8ef0904300b4071882090cf10ac43391128eef1b0c3bb48fb85460aa40ee882a90b750bc42d48f9856e29d247bcc4b14ee0af4608482390460aaca65458d8b1a31ba47ac2bd0566294a40ec81d20e923ce98c82ab056e2922122c02d048a0bba478c0cf037523be11e82ea91db039409d429b8bf60a6a3f1c23b05d10916101824505d90dbe1b78b6881f703ec3f148eb822e11a2474c2f717e90206040820490cb485c432922105ad239e5578b73060a2e2a430c8610d7d23960e383c186060f02471c2df04910cee0e1833a91c31ad434a48df81ce03bc01748dd820248d246dc6cb0669236607680e5005d22de1a188b691af00b40c8819300822172257c153095d23560d780871071234e20c86de91a314c42f6430d861a01e2467caab0c7523361d1870691974cbc0f2471f81fe1c7a416c4431059232611a9250881356c42f6433d8812) (ReplayFast.packedGroup 6 0x23f6469828883f723f40fd4a7b88f61e02530cfcd0b5e3f3a526c63f149a17d2523cb6f12992866443838491ff08ec47f4a0f84a20c82317c54d0c5d261e20c8288903314742d7881926e5254e6258c1105662f3a48dc4bb18d52406a4294131091235629a876e90d316bc864456b805a15aa430d0830e163bd2119c4ff04651fb60fe91c88fab0aac15c8bdc8cb7196c5b1474184760a1239ec27126911b0631394be8b7f17f4a7d458d8d421dda00dd2a70035136692c8e2e896b313426c40f182f603c2258c80f15762acc55a86c328c217ec60c44ad862a4e6a255d3db141d1196aae8a60882710ac83f4355a112098c81f40878426021a11cc1b504710bc635580f9018a0bc2122c027048a08120dec62725e5064e2108eb2822f12e44c3410385d21cf425540c18e820a32043c21504160e240098117018214cc2cb8591079e0f1c1aa87d511aa104c04385cf116a17b49e99343095a16f48f8828501ae01741d08063032611940818c7717a2299448d4103938a17bc1fc95a109c2138c61b85d914f62a0450586c1037a040c24e441393e618fc03883a10e0d030608b820b010e104c3ea85970b220304031806104a214c42e78389002617b49e993430b7a16fc8f88af30fda0a1406b8251002627142f784b52b4229945058c392a1e2ec44ab80c50c4e1b342588c010b1a0eca3f6c86114b912d62f783892b16568427181bd0fd9030608b83cb096e16442cb87d504a2104c043853104160e2400985ed27a64d0c45a85bd23e20a140608af300ba018c03084b510c2035c00989c50bde56845328a0b1872255c36683b3175e3002430cbd72b4229923eac41311ae021a306c523262e1552209c087002614c42c886050699021e08b863f010d045e1d281168327064c8bc80e70c19045e2cb84911202018403183a310d21f5408b846f04160e2412885310b9e004c9e993430bda0a1428885bf23e2543c06b8af3018a104c258886112362f5c505858d897612fc2c6491b928613ec08186c92a2e28643f68bb518a212fc561486197da282c4e285ef038221843f6c94302061b2450c82bd0fda2f0a480c7d50922235e2cb85f090d3045c10a805d039a235a419c28d009255ba3eac491010d045e24881168d131f544b94117896e082c04385cf0d1214c42f8934d27a622d41e593430b7a47c41e784cf00c60e24128828501ae11bc00983bb0f820e8c03082a512a612d408b810309f6250c52386c914322ed43f6935302562eea3f6ca0b057a37e22eccc870bb11c7e963870e84b7308412d46d5857a240234dc57917f1182636986088cbb19745c9451783ba1a6a0eac1d50da908fe28b823e803b076c00e425f888620ca0a4c2b10e3d021e03187ed04be05241e383d30416246c146917901ce021a0a4c25f06aa1fb40a4859704164f9c646880f09c2138c35581a705de31f212fc14904be5684434425f82921fb41c4820b2b42097a64ac06f06cd323638793b522dd3226387940f22dd1fb60a487ed051a0a1c06395a1008203ca3f6c20b0b2e0f3c0a495a101ea1fb246ac8d50701320e050948698ef4264846901b00e63fa20a4c149042a0a346418c7700260734077805d10b9321e15e954e9907052414684cf18ed32060368366903f207c59a491b86aa55ba434c0612add219e16b816d02d638ca1b3c03506cd217642e8190901b115c27742d79dd241cc0b48e6082930e9410a82d701ea0734267819102924fba175c4cf03250b5e38785970712082c10a805d00c20e8c16b8a3317ae0bac0e6808e85af16542c8801310560a94433880d09b60b5a433c5950b220cbc48d882b10d20aa4152802727e221fc46a88670a8e1ad46584869865e246c4158869004e4fc443382a496df10e4ab94af1a73e503c0868af0943b00dc5b78796834306840f04087810e2432417cf8f238242223a8ca1d101d1c3e3a88c81105e1c3c756482f84d609a475e47518ea209de4178f8f04ee3aaa5f3d39f17cd15ae2b582ee990309b4133826f1e190bae07d82eb09dd31fe15282a30d5a54aa5becb7d212d187e85b90ab0c3e42ca63ec0fb0fc92f9e8b780fb0fca203a5d7cbaf028204fc1598be6943b0aec15e8a1c98f32dec15e8a3e98ef0104ab74c738922231a637ca4308ea2e72636c11313a713ec1fd897daa7225f44e982f7131930de1f683ef0d5e30da523d51727b6291a632cc6b0802319a4aec95d1f96109475e4c6383721af41f84c6186e6168c1f640878296021a62fc67b00c921960e78864935b26b4251943698b7226442483f0935b26b41fa89b295cb260457583f915c9316679c915f08624532091c9d313f2271c09189fe98af153427d4c55830205ec8d6438b87320e2a629c0191d41314608184fb1286545c364943e989f22641f94c4d865a091a25ac153096930e61dd94e911d50ee601788990771150e2a18d1e986f06ac273495988fe2562434c24310d1015e02b80ae986b20dc5068c31839a133c9574081839a133c0c891fd010116ee26785ba976b2ed45e182f71591298e0be87c091d3026404e802e90d31cf453147ed8fda1b7c17580fa86df120423b896e8227044c4748869058e0bfc089422d981a31241828aea81f70dbc116874f01f50dbe3a7836f045930be2a68b7a9297013c0eb489981562262060d58b018249644a54c2d9d1e)) (q (ReplayFast.packedGroup 6 0xfc405581ab03620fb41be8c61042a084c1ea42e985b2168c1f6837d18c20ba4aca8c9085d3318427f82e887ab2084958818a85d30d641ed42d98b460fc405581ab03620fb41bc854506fa3184631850b09fe0d649ea929507aa0f5c1ed84cf19221054924850b09fe17b42878211041212c4644879905b2503c1748be68f33203c2778c1d10462d9c310854d21ce535c5bd44b18b960a321eac4ff18c20d6442b850909fe168c1f683f1036a143c630837d06b20e040d5929527aa02ac0d883790a16133c2f6841507aa1aac26d84b10b9604ec629945e8b97236495844b18a1613fc2f686df0426082c1778be687ab142c2d183ed06f24f5427f83f103564a542f684cf07aa14240da850f18c20df41ac83810afa06c42a28c630d7e13a449f846f092e04dc3cc84b100be316a258c41501aa172c644880f096213bc60e883f0c42439c0b381568f332094a2f467b82de3162328d1f713e615ea283cf8b07263e020edc3a309124e020abcebd02ae3c7465691c082af076c71e804307a2055c33d95b9190d055e7a2879900860d6427f815707263c9468f831f190d055e3cc83590a0e13fc7a281db1c7a0f4c7a385af195e055c1e88f431e5a010c33d8cd51e6e12bc328467b9e8a076c71e83d31e8e32bc796856126ce3c920abcf2d00aa19ec0ab8f24995f076c1e48e3c8f33076c71e8f4507120e8479280871e8e10341e48f2c881b16bc1f193ff0f1e1f720edc40d1e8e0f3c7a181db1e5a3d1475e852304263c340b68bd2881b076c7968ebd006a3d1429191f925ad076e1e38f4703b60f147a141db9e8a16bc75e852300865644a02845f0e261c5c38a8f2509e213d42b187990fbe466402a83a10aa63b542c4839d03b6021479f802f016a0d6427f8d1f19aa112479b84b908191e3e3c783fc995b0e647a24cab8a4616bc8cb845e9953148c02786e72765329e20c82910a652f4612a8532927706b427445678ace407a08ac1150545065635686b30d7206520c3c211011224ec3ce8bd1065a0cbc0c381370e3e0a1c9889474830f1ac40d68ca7030e139a653c93b042202243ce8bd1050e03d249dc6b1035a24ea652c1370e3e51d25e8c6b1035a2f4409b84e8994737ac7114ca1808a327e62980f297a32f446298c8297a32f4435881ad263e0f442724bd181120e2400891c10e7512860a384a094d70e9409b804118a64b14079831b074a4c9498e8503026e314c962804101e6019402980512812141c0e692cd17a229ac3058410993b11f40944b67901e2d9c1598b7e942b149c9ca42d9826e314c648948700a601440e682d88327064c50a4a81832609b412a8edb08423b7a03ec07d150131f6888912508623c6a078c0c501e1054e0a9841a98eb00d496d4c5184a208a2497c5af1f15233681683868dd700d43759590917f00d449746b5851a1c3c407463b9eb23e349b48f8089ab4e3c3874327864e1352312c68d0c75006635a88cd23ed005635c86b30d5a005400c811a89ab193426a88be8c3b04040df84bb0fe6036c9144551835606d409d453380263dec83285231aee31441cc839d0726416c830905d00860154643811d026e04e40998ee7209209b42998e5f07a2533c831802f016a46a40b5821120ad14ce8328c51073a41841cc905b00860e4c82e8c8720923dec7f081371dce148c9e38715233214f429990670b5e1544312861d0e2e1f7c136811d00aa004c6bc8d7503e20a8482f91b50b12404c042855d0abe00bc3e480b50ff646a40b383be8a674194628839d20c20e642994c519ef631d401e803520b6397c6288f7b18ea00d472f803d20b600c47f090650a7a148c2d785530f9e1dd463e8c8720ba4ecc1e4905e990f01541d0806498fb31d47bd80351cbe00e4773803d20b604dc1e895b898eb3f84832853d1ef6148c63a90670b5e31f263acc75042a397a63acf7b20ca3f8429e852318ea31f68c9855298eb41942d7906718ea31de109916e98eb41247f090650a7a3dec29181e51a4a1c6c313877120c21e5c299d05b0a664c72628c3d320cd3136020813729d10a76291829d025d30e6ac8845f0e2a13c49ab4c218a3a154c92d86d89803020c4464bbb8ac6158481846e78a7a1dfc3ba86e70e3a1f3c0f981e7055e1c220cac6bf0e5e4a5c0ca47518ac62eea15dc75105760ae415b8a2e97ab2f548bd82a897f33aac7bf842f1f092e266298b8888b7116c0dd4bd7a7de04dc6294bd3806a31d49ce47038e06189c3118fda97a303bc4258a6a83272f4421d819297a33e9c2128eae977716bc1cc85868f572eec3d54bc789220d34565860497870fec5ef47f38282472a28ac51513a9046eadd811a8f5f1fcc3d7875b014d24160e384790bf60af46734811892218fa3dbc2bd08f2071408092552a951eae2428371102224141f9419f8bf6191c20092e50f561eb43db87cb033e471a5ddc3710d5e1ae42429434895312a41ed91bb0d7d2ed6a1782a50b8614625d8c56303fd230e49388c286c30d849234bafa67e559a5c9c2b117a5238635788e096df131c9734af384fa4632561c065284e537424b800c95030144057432986520c945db4a4994220c1452f4a4787a60f4434b484195da303c62185851895116e22d8840929b2f1c5378107149123b629e81f281c7038c09d48a9888a22a20c1ca4703062532084c10911d9) (ReplayFast.packedGroup 6 0x31d404a8f071a4234a425e83e107ee248a0ecc26704a609a475441b994860c1450441b7801a219462941458e06251c7c340b980b6017c264400d8d760034358930d045e07bc05c86bd03720f3c992835909fe140c1e883c507e2501c0a281b7098610540ec81fd1992364c2188d8483b308bc0ec8e2683fb07f468d8cbd1c5650146ef41fd817218844f741b78d764a920a2c0b9001a0d6427f81b90d7a07bc1e283f1280e4c9435d86b1261a010c0fe81b7065a0cbc49d84cd092e11b45d78144845f07f40f780b9001a06dc35e81b90d7623543b79311078a13fc1f89407045e04dc6269518845f1ac449d41fd899e07be358845c83c718840ab41d999c210c46fe41ad881e217a0a2c3210289062e1a1806f0db5061e2ec846514fd051651980fb1af502e6358800d035a0e942744079837e545c255401180b6017c017400d8316003403c8187196900360c58145017233846c6800d125635b414880111a2609546b887132316227c6ec80550e361dc49ac879707124eb461340b9801a084c0088037031600346898c8505e605147118ca3088a389c1178d6d04c202e46b88bb9088248cc38986c50e6e16e46c691f505221fec0f7823103b216742db93068317062c67895210021062e00682130022148400682070422078c01b818b1a2e1d4467641e383fa1cec0f1826f197908be196832f1c3d078e0a2853d00221e740fe873b00f200f40f281870e2632f464b918b05221fe20dec39903671484585400d8022078c105800d042a33c46c68c99031700f496b871b0ee209d2006d35900220cb40c58da71a2600f48b887130e6e06cc99f8dfd001a4c449cd81bc801b4cfc0f18011065a0cbc35d85d1267e37f400681bd885e3382006d33f065e04dc00687250f8d06ce1338d53028a35b49ef8291059213d4117418b83c600441ba85b503160cb4197879d03fa01e41438ca4831704740a2853d006e062c09b81bd0019062e01b8089035a06cc197818b010e101414288230cd61534407825b061919ae0a2832d065e53546798d5d04aa0a445b14405810e4cfc0d681b30112062c2028597065a250c62b81128b6b0dd424a931a86eb078c008832f0b6a19ac1ba8285010e0e644794375a6360dd404393ac86eb4c4401686bd0d7601549a2854704a217841ba8399148119ae2da81e300220514196832f14660a1404388af256217bc1c780550a9a36646b28d4b05220b245d945b583c60cb419786bb267e16d42e8ca33010e314c12785c3051a010456145b5865a0cbc98885c3049e021c6294405999610bc6cf430d828a33cc6ae92d7080a331a13ac5210f41078e0f181fd065a022410b8d3507b507f6186818700f1078e008814503c61e7439d8079007a061c64d8cb5192e32e465e821704ea14f42da81f5116e4db20f1c01110a22454196832f0e3e078c6f58d131c4e369c335923283c70cbc196871f2622022435886b70d22078c14689ff101e35ec3108dac83c7004401b832d1a6a078c0a2853d065e1c7c020813703fa26b46798dad1b36174445b41e3828a14f400681e325e527fe19681ad0366062c14680fa83fb0cbc196871f2622004469a81fd135a19ac68d8d931be228cc5e9815d2add26b6008832d1a6a00dc4d692590ffa158468049ad8732004248ace231a2e38ac6d58399122925362b1858692570cb4197827d2551230e9fd83510a423e2a19dc6cd06750fbe44c83ee90d7170c259467b95f20be4567416f8cf605bc221842b22a5219e4c684bb13fd217612880f490af0c7410b4825ab2a203a3fccc93001607ca000c53b0fe624d43e7800128211fce29d83950aa91f8e6f9931c8ad3146432785690d291e8e13f938e89b30c3c26c437990d60de2250c64d09411e4e3c98c128f3312ec3f9477b81d62bc23a9c1870ef51c8e0218c868def0d3c461465f82a21f8a2fac3071255168e1288a828b0f149c2c34509805a2b4a26cc02d0ea512c6016885c88cf0e244d644558e460daa1eac1590cbe54521bfc4cd2b350df61bf92a686f3182c42542e98092461a16cc6c90d8a312a0dfc1bf0382070c4b442d79f8a0b5c75e842b1f950b5e21484431d65058e43382d71cda059c77a415f88d2119c2a28382829309441b44107841240d2051cc6109fe0d6416c82e90a1e142427f821507b2028c31f84db0ff1028e17482d909fe14242d18c6307da0fc41ea859718c20df410a83d9096e06d428783810356028c1bc835b0a160f842e795930da656549ea846f0e5e17d4958815b0c8a0944109820b058e041c0488149045a057c0b18a5f14220c1453b4163aa2e036c56b8ac108aa2b9a0afc329129a058c0af84d91c6d058e56b8ac114220ac4282415f82c6057c37286f70f46049c2238a71080229ba0a4c149096220941cc8e59204a1e647ae48259cb640bc7b0879982ce3252258c72b0f320e6474c84b11f7d1e667448fa50963059c640414982921cac78883991e55052676783991da5041e2be80910f3215f441284b127b6498c08381491786271a083d3db24c6041c50d44b18962299c1fd89688963545c06d84b0904b3bf4410c3991e111e663cc8a5f15ae302430e8c0a8f334f6c9318a7702922f3a258c4b1157e2b8c56d8add0cf2180c05b44b18292498c5644107864a4f6c9318a8b150e294c0a087f3020e469a1eac2e90b46))) (q (q (ReplayFast.packedGroup 6 0x19ac398821e85f719f417d41f9805a4ab40fc42c98fa20fec42c426b81ea0e1c0b14269805223041ce9084843b17c4a30815683db09ac1348156805300a410e90aa805300a410890710412406410a90af1f0e19bc47787db0fc2467c38e81ed000600e45d88163058e0b24820939b14d20b4a0f6cf870052082480c821503da42ba10ec6bf07a200a610e820b1f0e39ac01a80290712104c1d08a5c805300a436e87390d7d1b7602186bfa10246cc52e4413a15a42bc7c392bd211508767359019215a104c10e468387f2550a209c21320e23e1c01a92d70e361bb43b8938504ea42ac1e79080843b3e1c85690191cd60874857418190c21c2c209417b82f606040bf459f890e231a2c1c2f3019e054414280fa89a31b2c3638c70811700cc37980e101161b7222dcb7b147e1b545cc42df83760b7c22d44c1865e456c2218f348853564493b8caa859b09bc5e8411790ce12fc08b42b5856a1ca2071c9c50bde0fec457408f81c6023a0b1c1631c66130477583d31dee3be428e85af02c638cc2608eeb085214d40ab83c907a23bbc77a85610cd2160c3ee91991d563bdc77c851d0b5e130477582cd1d7d10a62608eeb1dee058c71983c907a210a49e042cd859a4e920b1ceab09823bac0b18ef91dee14742d7959108be3afc38a84f1059a49ca260c34f1dee3bac1cc8eab27f61dcc38e86be88533be477783d708520e8477644298b5e15841c483e30f221de43de800909820eba166cef70a7a3be42d78393073a3bb477987e3263e3bc40ab81d3085238cc16686e309a2167c77a442987a210a477a42fb8d0606ea0b1c1630e5e3baa0b1c2151c66082c765806d1d5600d477b852304263ba439d8a1d118649640b1876905f60f2c8cf91c51ddd1cee1cc8ef68e5f010c397838914011cbeac18eab1dee148c397939d07a638ca397c3a11dda1c4c3ba83c71dde4ecc75f46bf9d562aa477546bd8bb6055a265c4cb11e1151623a849a870f1af435f8a10854b400c1c3854505490ad652282bd05691ca652d8bea8e3f0404a2b45ad903e287c2d6448d834e1232386d3af27fd1b9620c902d0e4d1b6e3e092b08d7f036c06f8a368d7b036c06e8aae8d17021c10b4687826e014402985d88517072466b423d861e08f41454681a64a18fa00fceb5088a3f4200bc017003e149403245f3961a125a197c4290856055a18bc26d065d09368168793092d092634c9372804f1a2c01382110d1a0f7a0eec5c304fe17ca013c21104fe1a342e181dd0a6a0c5c126824915f6009c2f983dd0d0e1a04add88551261067e00b93e0812302440cf46bb8122204a35bc09127311ac6048949e8d3f0244983469781222e92347c0910f9519ae048870c8c67024437245698122202a273c0910f99139604887c889971a1c34081ba8957014c958435da16a16bc8594077941a0d7441b405980260324022802f094e01dcab094e909ca0164356863280ef073c0e694e880eb01d403b869e894f202404b934488db2aac320418d898e053c0e6818c82f3129c0bc4383806e4772101c07f0cd507ee0438203042d072e78783951e3103a60fd8193150209542658ee081c7004c074813103f102ae0e58013036a014405580e286f7246c57f4357a50a151c006416f8d6205bcaba8156832f13340cb86d1263a1382132c7df27fd03de13280f702ae098429940f784c603da0cbc593099a14d434b831d0ad2164c26686d10a6a1a3c32a869727a248540cb835706a6140c27f80130422138458684e707ba069c0d481ab07060dec0db824c87071d5424b437b87060fcc2e8837b01aa0ee21c1c3c3003e009c1c184ab08d91ac60b78c5902ae10a479745698b26133429a92452b2e4bb407a403b9d7200ec7d6400d801a15a2352c00d15a9065600681948d3f00344464525801a1492348c00d18a919ae0068c0085ab003416a44a9801a12a232cc00d143117660068a628ba3003452a417d801a05f22e4c00d0b9117160068c028b7300342e2415b801a056a2dbc00d127d16d6006887a8ae300342b84409801a1022061c00d018515d600687288aa700344434549801a1cba295c00d2b6912be0068a88895700342954465801a1a7a22ec00d2a8d116e00693dc881f0034ad84405801a46ba068c00d01a10e3e00688428377003435f417f801a06ea0bcc00d08b50166006817911be05fc02c437584aa09b47718edb071e3b721a1c25504da3b8a197c26f02ad07b629481ec830b071c0c2432d857a53aa0fcc00d03961a920ebc1d703f10c36006857486170c3c2ee425b858e2d92129ca93160d09160e787fe846312542f6422f887210ec0ab408f8396023a0fec00303cd02567848ead03fa3bf404a8f0b0b5e08bc1e283d11e02152471a422f83fa3bf411783a11dfe0e2404a8f0b0b5e3ab4a0293731c6a1f5c1e4879506163c02117c0951e1607f477e8f07045e38d41e48f010ac208c40ab86690d2e010c01688191dfe015421a8f050fc62bf4257870f051a2e8a118c1fd264a3bf2117c0951e1616bc756852903fa3bf401a917108be1c5c38a84f10fbe466420b855302ae0e7498f8f0483fb20847568ec1012a3c2c78485af117507be0168519040a196412240959e123ab429182151c6a082c7668035010e45c4389871b23461bb43b8809504ea3bf204ac06d006a0f1c1e785971e02) (ReplayFast.packedGroup 6 0x42f23aacfdd00c645ac85e8755224a0e243bc831724b11de63aa9125007a1fb41c49361217a1d5489280411ad609449c582cc8eab42f41c483a50e464594286913b22d61d443f987cf0eea462c806864302e6227c2248ca722b51d46294956c8ad70bbc48e856a82f705ec0fb47378c7e203a188c3110bb9095e3248b5c81ef03dc12b826f0e6d1d1e29d85230de51c7e92391bf247d1a3e3f7868e8c83543432046f7840e0a32320cb7b05f22db2292cb6718360aac15c8be08a1b4b64426802882df1434455816e89a70b342694307900a149210cc3070431181e23a871e88c714a436c42778c0e19020f6c1ed04ed0336066846287631bdc1d844d18d9a1342196c1c706591cf61c9878e8beb05742fa40918972024208dc11b037510361ce840c86ab0b341aa45cb8026172a30ec4750c39040e01681028e7708d4151473784b209c475447318d221f02397c1631f1609e485d425782ae14cc12b80f68e5306c448f470b8e163d0478c84271e651c2e88e844116bd1bce696862c89d724bc7c6446388c621cc9d5402380460b342758e5286970854878418b958e0d942188692820b491c18292910755023692387630eb616140a0923d06960234082818a8dd3197c48646e38ba603aa36ed1bf248d099613287168d7f0e7401446b584220002354c0290876058a34cc16304e641da33ec27104de3aea335c351236e4c3a332d42b125a28fc15c8a8c8cb7073426791fc8caf07240e28a66855f195c5df8b7b055e30a232bc7d50cb516861fd92be8adf070c0e4897a8a4b565407a451f97c6295c1588bac881f103c6ab4505827e0eca27ac6d30f1513ae12c8e428967121c37044ab890e4bba24ccb7916fe2b1c556448f95b200a21f7c01307dd112e29288d887e304c42554083913200bc04183f0870b13fc2858607149902b605683e701460e1220bc901189d104ea798039122d0fb61d08d1e8763249c72480331d5d0b4e0e480ea85974bd4041c08302fd0a76305885a8347040428241a18002207207cd1c11f3d03ae36385a106c5023e2ea862e80fb06acadb40058a5230e2000c005010e0002005c48f0fb9001600083a1074a010c031807d011e001400581971169002ead0956e800b023c119800b27160012047c9f30e0d01f603e80eb000b00147ce907521e23fdc86890530a52095414881a0800b00141c4808f1f3e3df47a68f931ed2147429782910d31023e0028389011e3fc47f18fdf0a76189c12a860c811f00141c4808f04a2568407a408f8a7a0d1430687150c4e466483b937320d500160148ff3219e43a48758f99209e023c9b992bd04aa0a4427a87cf000a4dda075d5a12a7901f61a9802d012a002c03e82850b8614642ad808f01d6065c06040eba5aa10941e883c5098654241658e7a811f433c874936721d501f6005807d13e624e448c840f096501f60cb85f0801718fc3f286b4800301f404a80430e7213fc50093250e1e000430c863f01d6002c8698f9f21e214ec01c83931a49002e021873909fe0004992863f01d6002c1e29325112a01f4146870f011e3e747c9874707da0e4c5c040eb8fc6347c3548722811f4c9431f83d100fa1c3c075808f1d0207c486e40eb9cc207c4836408f87a2010c30c807d012a1ce428d862d0e2a46642d7937318720a7473b400b80fa0254992800100861ce4500851b0c32023c22190ef20e63e6c03e809500724c940218a010e72146c0008619011e0a3438781e5088610c438990e11fea1b940059050811f43d483c90f31f4218b438a91991a823fe2000c07d264a0a34387809500861ce428d8a0100020f241e88a47101e0284047947301d6068c07c87e10e3a1d9c7ce873d1ef9068e2a683fb08ce43bc9ea811681f3474c20b90da811f43d48798fa121be16bc01c865680034c940218a0100fa0a34387880f0002023c87a907921e63e847fc95910e26462c07c90d5113e0a3c1598c2f16c103e6992807d051a1c3c40787e500861ce427f8d1f09121c8a047c07d264a0a3404a80431402023c075d0f10e7a41da047d32500fa0a34387880f0fca0254047873d1efa10c4a02906f0fc641aa047c07d264a0a3404a8f9d20ea3fdc218959121c61c4c3f186e5231643440d1905280fb010c500932500fa023c64f81370fca18fc07580f9026204d4016805b0b9605f616a821681d703940638664811f01f41e88ca1026e56e203ec0a100861ce42818a01264a05f409b805b01d6023c03e821682fb12ac021806500a205f416981cd02fd0b4e99280430e72140c8bc80eb2812053402187390a02280494140eb826e03ac3bd87e50c7e1992165d0e521c6433438690d6853b4c7c74287e31cf610c4535809483fb094447940019d02391c7418001053a07f473a803d15521c6c3b8937883fb3a047308e470a4607f473e931f1d0a1ba413782d30e2a46642b7429d8a7a39520fece47264a3a04730862708de3a1431f81fd274d00067418e811cc2148c1c482cb074a0e8473e8e770c4e16bc29d829d0002183404a8449089609bc73d92871d090b2e1c491c11ce907f61288e811c8e398421c8e750b9e0a3428f86e9086a108c73f8e7b079e0f141658e831cf212642b0839d0b5e13ac3e787d923461c740fe83b080171cdc8c58291279e002c47640ab812a544413682571ed1023e055808e843f)) (q (ReplayFast.packedGroup 6 0x7be14782b30bfa07bc1fd81c117564b4c36183ac83df048ca7f86b1139106560d789ed023a55344408111067a04dc1c5801303aa4fc400880b5235204cc01083db076e0f7c19882172506059c0a8857507d2065429b87410363209430c92ed0be106560f7850b0c22151c9a588ff032a21120d7c1d527e2004c19e83890b2e1654109820b066206bc099813700be016c00881f90b0615ac63641afaa9a220408880e1051e0b241c48c530426082c2ca954d01c20a3c0ea8013035e0104627890101c506be14682850b86093c48f81b10ad50386aa6855b01c216542cb801303aa0b74aa6833d071206bc30c832704260cc41268bbf17be0c142f7809715890c9e1fd8326835f0c9c1fd81ae89831a1c9d641af81c216542cb801303aa0b7419e8389035e084c10583310982238c27d850107e624041268bdc89831654424887f0e0e151c3098bdc835f03842ca85970026075416e802107122d8c5bd83810426082c0d783f10662244c2b5874e81c355341938021067a0e241ef888113da04440f087190e9603845eb838b09820b0c1fd84cf28c5130601083df01c22204aa6811103aa0f6c1db832727e2004c1fd82418c320abc63c921b1826004429b824123da4a0a070c0211102553408889ed03c21c643a5871b0dea07541ed83b5064e4fc4009833d0982047409b801105860afc1c583b1016a02fc07083fb17b64bb42448bdf17b20c1457b44c1aa9a07541938013067a0e2462984c10aca15e61fd85ee8acb0084440954d022227b40f08713231607541ed83b7002624045258c4f0e0e146402080710716209c88085cd1152227c76244c1a05a1592193c021098207541ed83b527e2004c19e954d110227b408881e10e361c6437a874b064e26e44e1899113820c94366859d0af2047409b801105860e2c1d880b501c24bb424489c7137e16fca4d457987120084260954d1102044419389a503aa0f6c1db801318a627144808a4b189e1c1c28c804100e20e2c41391010b9a15b62bc921e864f0e2419e81d527e2004c8168327017e00442b2c49706922404a91432787120cf401084c107be40b4440954d022227b40f087190e9612dc0ea83db076a4fc4009898f13522f5c4d889b3135e16741c586cd0aca047490d80110586090419389a68acb314ca16834906be06d41f98895271e30c433b455b82222202260c2130b2a165c0ea833d07120cc42ad820b0981156e1c4850107e61abc8f4450180a24eb495644c1802631b4473856b11c61ca216ec5010a2215b452c41d58042075410588a483ab0754440802109820fec1fa89d705ba084c2cb833113e20be418289cd1862260a16ec9d70d9a085c4f6885707be0c6c18789f1096e260c4e686492aa20b742b244c1871207544408021067a13041fb8c170392197c10b885707b60f7c179831b061e317410184b715ea2fdc32486c70e925544931855b08bd197e60b82130b2e0cc462e82f9060a2fdc6188af48983220401089dd0982084c2cb833114060be418289cf18622622260c9dd042e27b442b83db07be0bcc18d830f14060ea425b84c31312273c36389fb2aa20b7425044678cca0feca1641d5aa9a22042338111867a0444136813707150446128838904ce09b419881d5071500861c4833d2a9a01d401f811100420a74107402187120cf4010803f00ea55341c5888104da0444629865f053e084414285c300ca014410a801301c6292c48f84c10d120fdc60b8b9314f913061fd83f50981197e0098467189e1ae442d82c882230e2419e954d00420e2c440826d04220cc410a89ed00ea00fc009811d00b600bc05a91a902ba197c412861925da239c07d83fb02220aba32fc03f067a0e2403a821513da5534010838b110209b408e801300b600bc05a91a902ba084419882090cbe4bb463644c193ae25b415889bc80430cf41c493ad026e00821c5c38b098107de9d6813703ed15e61c988a889833c3c1c98f1886cf0d146b892fb1e310c36298830c859727142f783f9030d083e24b902d01c508369b2898683ab314c9588691031105de16583da82d714f429d900481033f743b5820f02ee0f248a5875507a245a43a8916b0102010c00993ad00ea32440ab802f023a02d485e8317278e21d4389816b0976468c87a8d21041a40ea0bbc75122d61d54040820f00861dac752803506ce44ec1a083930a7642f4806804f19521b9c8a5836b00264eb41018157062e00bc37993c7016a0fe43418713135640ec2bc817703a90d9e3aa80810ed64eb43aa820f0ed61d4498e84ff280e0f843f1915b1d4a45ac040804302ae02ec1b39169078a452c85e8317278e1c4c8d18d292076019408e887502ce081c87a43678ed6083c3f184c082a705fc0688152841f4494107839922d5083e3b580810eaa4eb48929259062e42f2040c05b0102055c01c900d00aa44ec025876b0eaa42f418b854122d61d441c986e71a4a354432140818102449402a913b041e45aa010c021190502063b581370042320c3b581370f82057498e85010e62008496282511d4a0d9c036808120751dae8b2916b073a3f743b58ea522d6143445f900c8ed71dac3bc900d1fba1d448b59165217a14bc3e783d107921dd48a593b322761deeadc87228ef345ac1ce91648ed745ac8b2912507363f7401e87ed06a21dac8cc900d2672) (q (ReplayFast.packedGroup 6 0x272a11dc23b25da004c0ef84cd032e4a540d4825d0b1e164c1c0425d91f2004c0ef83d7076e0e042f59596847727bc97682bd14e60fe453641df915e4bb40ef89530476305425f895303be554c0ef823b182a19cc12e80a5052615d4923875d0e5a208c1fc91e103ea1cac1ea871f17920acc6214293a48e1d7c3f3829304362f3212ec8a1167d08ee04b88ae83bf2cac60688af012e167460786c9176e17f4457867310460ca40ec8ad704ba2f8c18781df12a608ec14b8c0a8477191c0a0823a852f4f5428a425d865219cc5db8c0f0bfa1b242ce81d915ae04fc11d86491822208c18e85970ce6167460786c9176e17f419481d915ae04fc11d864d0d46302a11dc0a50ad21aec39a82970fd1077e4118013017208ec90441d98382072456b41879552077c1a280351d2105b6457818707ee2712090c523119502ee043958281572b5ca81897e80df02ac0ec816304e609747b340339eee165c019808700de0f3c7b583990416084c7b4828700ed01be2ca8087006601bc7b583d31c86084c7ba85331ed20a1c8b7816d0cda2aec3b7812080df3dd4019843f0a6500ce2c180bb1ede01bc01983cf1ed614841cc803704ea1da43b991a30dde021c378878d02ba082c1098f571ed234a41fc822c806702ec0198ea90112151c1ec40bb878e0f2c7b58f75006e09d43b986ef041648047ab93851ed100ce01980bb1ed609d43b986ef0b320f2c7ba816910c6082c7ab45998b32059c1098f688b333dbc037803301763dac1cc8521143902ee298934080673db41c9853b068200cc2988599263e3dac13a81b30ed218649a1820b1ee23d5c7a480bb129516662cc8087264916667b9843b1ed5160e10a8e428af326044ea89eb0e3e2792296c52d0ea101ce7db8f6100e63d4a2bacbe317e60acc5d6456d884a108c0ab452592ba255222cc6ad08b216d2117c929045e1e1200fc525003e3ea22b2c5d325a1156e1c3809484a7534c1294557886e10d40ab417982f2106a11ec23d28bd093e13e824f2715151e04388d48a6f236c3b087ef0ce901f6270807d09c514961178eaf087a3ec2287c5ed0d0a19fc32c4363921e1ce20a9d23906c50336287850b019a054a280c21320d208547318f7f0416405c043908527461c6c376803500da4e1423590830982058a250c83d1f19126e13682551dc908ee11d86552af60042234c02902c6109421e90a888c3037435e4453826e04d420144478efa079a216d3430bda16f4234440b89c2138c35694f488130c6c10b43e9850605d21dac2ff05ee1e220c0c18102c50eb660683f913a90e2e0e481c313110cee1598ac486634f4c3074327806a16ca174c6d703cd049607f812485bb12240d280c9081647ca164c0f5149e058a149d2470eba070c1928361027e0a4c319424f812e2bca126c557012e0ba2120c53d036508fe02a8658843b198c10e42318d9e20c20fcc0f50cee058a0f7c48719fd07560218c5e83a704e416a8010837f0c3c0ba41a5812e06920ddd02d037649241548497035221c20ddc6ad0c1617ca04ec09d0132211a0cad1bf066d05860a08104827b04fc082412398a6502400980651096226402a846081fb303c1828aec81ab0444aca80d5182230fc5fa8c4b15de17ec2398123106e312407e833b05660c2c5e740fd88021d843d6849b08a62f3c07e873a82473044aca8c4b15de27ac36584bb028211cc0e4833907660d1c3b080d717161eb4403849b179d0356088959509720354a64842d060a048c4f18c3d0ba60b4a091c6dd239d035606a898115ae2bb45738acd0ba6547c55780e11582126c9e4867481c3043439d40d581aa473c07087bf181e27a43b286c7060a2c22088c489254a1ab43a240e1a39e1ee43d6849b0f6a1fec3d384010ba62bdc349844705e620dc0898bb701ae1f0a06acc09187a070c18286e2811b30ec6208af7188d00861c4833d002600840ea80e1051e55344408111035e0f6c1ef83b7011a13041c580d5138a21644808a4b0e0e209c03894810ada440206ac08d03aa00840d783db076a0ea44f683df2a9a220408880e1051e15e430c812301b603541fd84cd151d048eaa68881022203840ea833d0712048c15883fb00262dec56f8901063614041f94123811a06bc01083df07f6133c50b40d5807206fc06d8a79060a1b1c19c87630eb648fc645408d804206bc1ef84b703aa0f6c1da83a913da5534440811101c24fc41f08013067a11bc08e813700220e2c1d880b523520654179820701aa058409e831d061e1254244808d1d2e25241fd812318e20acc6154123a5a6498c6148c2315ee307a046c1d3036206ec250812307f602c45d58be9011a2ff2091c28f024627443c089c883770a3c0dd83fb0246276c3c089fc83772eac611878118d506c64a483fb17f504f6440954d02220384147882503621864976910128c2149206ac195035e27b408e954d1102044419e81370716004c0ea93f1002202d48d480210762016c02f813307b60ed41db83df01c20a3c74980d5027a209412086190b4104f6179813707620f7c25b83db076a0a3c009831d061e136c09e85ff108904f62448495023a11bc2e78231081204f411f40d585e6047425b89ed051e11bc27f85030a6e173c0d8868d092a122426d830f04fe479420a86170376035409ec599027a07bc53c84d118f5) (ReplayFast.packedGroup 6 0x32dc0d74077810e084c09d820b0196043414980fb0b2e01da07dc13b0416032c08682930312017c04b805b020613b407d4189821a18fc09d880f08ce11ec014416f92c60fec51f413b821a032c63b410d8b2e17c44f986d3081d032e09d810d0196092c2e394e5048e1c9c31e8a3318620624234413b821a032c12585030a22142c12387270942021c68f80b90a06082c109856a8197031c065808706ee314a086c087021a100c22b94f4821b13e49e595a10a9604ec26183cf09be542408685468277152c09d837d11261b848d5927f0486106a09dc41902dd043608682250275152e27094fd0e8a130c1e780f52a121b7a2a3c0f50dbd14fe41d8b0510f10ab630f86c122ce188c8ae41eb90b207ac15b82ad137114de0008f90871b14fc32e838c8a6750c44bc452f85b654241e4922c83c7078c0b14519a2ba10f48b3432d9d6a38ec79e8f21280a3cea110ce9f226a02047e8940522c5050e8b08fcf1e7a050c804403d806e00f4728412d844225dc50289c70a322784179832d0ec211fc37d80ff038e04b2110c52f0fea271c502822100c627aa110c9e1140611ec110452f938e146450282f30eca2784a75832d038625dc04b898c8a33281415989e0882f20dc116435791c20d5a174c03905d1004e009841683a7004c0e9401180260042225c0130895020e009808289e7004c474435780260d5a05cc01301710036009800c8993004c26444d58026236225ac013178d129600988968773004c1dc44a18026172224dc0131279123e00988ea88f3004c44240c38026030a22bc01310f91116009882a80e3004c03840258026009221fc01310fd10ee009862a87b3004c30243d3802621221c7c013071d0f1e009864e876f004c41c410b8026042a1c6c0130a310ba617488ee8703426c2d7909c82f3133c13540d1891e20d427780d102f10d2e414849b0941072ea2781cb071a0e6c791434593760fe45e241a58736077a064c0c90082069498a43398002251404a802d0002148c19c90690c5a1c548cc8fef073a14ba19cc43b01290cce8c6809727150a46148804f11d90cae85e826384c6411a0c7c31b039a053c263832b2566063a195c31b17a90ca64b5847913c50c4e1eb8b0307bd0bde2e985fb08e6335a168c8db066607244f441d9838a076404b8a5e852f15a439a927a845b03d42ad41ef88ea46c20d6c1ad0da647a46068297189208b40f78a72852f06b414b82cf8bce0b7214bcc0d248a08b45398b87056e0b22116d595035b08b46238c0d0d960a5c5758a7329c6515406d86d5059206b40b18c3b01fe2f2ca33900317e254f413e939b05ee0b3c0249069087e41e2116cc0d011a0a5c5758c0d0386311c365831301ae0b4426684c3189208b462085d309390b4618982d1170e0a5c5758c4725da312411685d3097e42dc141907286270a5c5758c0d0386311c18f8c3b0bf611cc67394b10b9e3124266819710690b7618e837e85a30a5c5758c0d13ce073c623825101be0ae41a3816305ba30ea14bc09729c6311c5399455248a31242e98029092e30340e38ce7052e17f417c830317962fc4a338b86852f174c29b902d1795081694b85f1241208120f7caeb03de058462041ef838e1b1c331822d06721d8437d8aeb09860a5c6238cff03de11bc61d80db020254fa14bd2fd15d509760ee834929c904e636988ce80eb13cc2d78ad0805f4c941ed402d8002431c0168f9d00ea0f7c1ed91c10002431c5098021005e025414b90f3085e438c22b84a480eb00048638f9d010e47045098021005e025422090ef085e0f2c8718cd508ae028c9c0402f80020972016c03f0002431c01682d10712284c010807500aa4f140178065012a04e40ed842f21c6115c05680d085a33e7400090c715521c6c3b8803d23ba0d2a14bc095000211148634293850e1f9439b425d8712008465b8a12847713540374027804e17c210fc251096a03da10dc4c3253d062e29a81dc828f19241df40b18656087a046c3250476023405882bd0d9629dc4b5814714ae192419b875d144a077c539859d09ca17ec8168a6e828f023405882bd14e602340ef823b01620af44b588f928ce1a9c53785fb14ee1b2c19283f90b3a29b49ea8a710c8e13943ae924718622842058c9e90476312c058811f85e603f417c84cf039a26d45f940b1811a29d411d8c4b0d8e071c47c81df06721d744f793d51886191c05891e923d61ab4a518bf3028e1a5c05286a68163310c62586c7038e0ce43ae832515da21040a084bd01620ecc08f8632811b08ec0ef80970436023415c89e918962bb40e492470ec61c1404b8aed04ba4ae4621408d847602340c589e8811b077c11d8097011a086e1798293106d023610d81c90d96025c19c87630eb602345778b8b052e31140a084bb0766035c403831f17ea1fc461f4297a7aa248a046c097011a12fc25c8ae927aa2b92046c5d30d96072419c875f0fce1d843f7809705a203ac33c86a124921ab430a8b0d0e8a130c23786290b5e0234574421b812e27ac4c089ab060a491c25f85d303861d7c07587e713ca086c26189cb161a1ab446442938bba044a0c5c1c9012e312c07e8aed0d8e0ce43b1875f0e0a1d6c3f384bf04ba062c621425da7aa27ba11dc1df04762b8492286d12b4e2c344f4898113c612dc26282b9038627944d583130a96))))) (q (q (q (ReplayFast.packedGroup 6 0x15648464035a8b21f8c01a41d7a63e42ec2d781d707260f1484990b728b21f8c19790a883af0e940d6410d821a4c7c7c7824702c6427c01c8231217504360eb931d0a061f8c08681dd161a0444355887683bb02ec1ee8247074a4c7c0ea852f051203dc18c410d874a010c0868c5309860d8a086c0bb074a0f443f181dd048e058c13c81e50ece1c5c3ef931f2b2a0434069828928c216220f2c5af070207c4737410da63a140c27f87e3074a010c1f7810d291648120eec0bb09d6141c0d641d7848e058c0eb83d103ba10c47c241dd84f210c484a81f11cd1075e98f8247006b20b40b140178176090c84e8035002d02d613c8162806b02ec98f83c5016a1c8c01a9090816b04dc3ab4035817642e41c98f8d263e0f247388035263a140c05a81d70c3213d42d1944083af02ec7f683a5263e42e47c68523263a125c1e48503089240b473885a30c8600d422340b5a63e02ec09b83c50ead005e05d8029048642747c680b503ae0154391801703ba058a00bc0430176005a0ebc0bb1fda010c84881d700b607940b1801791aa565400b84d50a2e02042868263101d079605d802903bb010c21e92650101075e0219265049505a612894e4816b018c02e80bb0742424485c8029073a090c84e8f8d1fda092c29a825902c600e405a83e106d61dfc3ba871d0f9e07943848699069618640ee40b59f1a058c01c83c5079242d47388169016a10ac85340b5879239c48488fed009e0d042e082652726106c80f80b503ad09961e2839e84b302ec1e290b5083e429c98583bd0875092e05d90b900520e7429180430102143421e87f302c61f3c3ba8173214e0f149f394e8848702ec7c6824b04ca02ec85c824b00520e747f6853d1f1a096439193250c7e14344f784ed2b424f54121884084b302ec7f690b900520e741d48f8d21224ecc3bf87750e3a1f3c38486190a1a14d412c88d503ca1a640ee834a84cb02ec85c8fed00520e741d48523074242449d9877f0e3a45c412cc0bb006a39c41048566849702ec1d4931f0102091c05d8f8d02c61d9c3898775049642443f18431214d092e05d90b907264ecc7f64247874a010c26081370db602845b54243806a24d2118c51d04ca45c2116c15d143902de36185fb0c0e024405b95ad0f52169c5f741f78cba01c2093c47d024d06264d48b7b07f22dec5ba818916e61eac9ea8b7716f207dc40786c90bf608b404b9245146a2dfc4ab864709720244a3080b72b3908b65568b7503122dcc5bd87ab16ee07dc40785fb0d924f545bc84730976100411691ff09264bb449c8b7f0932191ca3080b70eb619c470a85a909cd08b65ba818916e626a43d58b7727aa2de40fb880f08e607042fd8a3527b2040430387b10dfe049a0fbcb7527aa2de40c48b730f562ddcaca8c73173628d45568b7f0c8e18720ddc17505d902ae00c8597046100662f281f90c6a02ac1c78549003207e492285e703ee02ac2a486550bca18d42e282fb263e13342ef86cf0c320f7c01f81bb06ae14ac02a806f104a0192055c5e7099a17942ef83d3015623840fc931f240107e62668cfe83b30c3c1c641d386de0ca20a3c2ff028d06be09981d2827707240ec410d8d72116207dc251191902463618090819711145da403380ee00cc06586d3092a47a441b822c806700cc2f88077006602ec0d7848706d2347a065c5f1006704340198805012e01dc23380bb019606bc05d8077101a125a019c10d017601dc09d80fb090e125401983fb03f213d40f5403381ea0b24527831702ae0964019816f883227d207dc13b021a03ec0b782430cca0b22121d4d107161344055807708de122412393d50485091e6348c710bf60ae42eb8cd684870e2c2be85db07822bfc63580df093905be07d80ab1852277456f8c2b03821b0c9ea8c230c8e050448140fb815601dc2be83fb11ce03ec4ef897f13c24f5436485d513b612f42fa814112d21074244840113b103ee1fd80fb07f6239c055807708de15f424493d50486045c0b74243940a26344fc854d053505be2ed86791002200c3f7870502de261440a898a82df070c05983c113f904ee08680ab00ee062409d88252b2a12240b783fb136e26bc473897b15ee4f544d8416f815601dc237857d174e2e6455b93d528c217ec25f8305173e02dc33c413b831202ac2be807902de090c07a813b02c60ac412383fb174e2adc9ea84bf060a49845cf424789ea2692121c16f031224b416483fb01f506264d483fb16f50436055857d021a26ac5c58b7303924f545c284b9186a4982086c077021a06241808495045b084c1164189900a04360869473035a0b64055857d182227540ec93d5181612e4ad688030e0a062418092b915ad062604b84cf11f242da086d4730176023441740ab80ee02ec2cb8087063204344f78189012e17c410980ab1246502c28a40ab8bae0a4c15c80ab01be016c9d681568313091c043810d13de0c642cb80bb00ee11bc121824b285a0a4c2ea818914050a4e84483992175092e2be83fb07ee195c62e83c1182d090e2be8242848f043446b42439246145447283c1039225aa086c0870b2e565440286d3060e0c3418c810d0276055c2ed82258312280c1fb8c5c83130fec1fa89f08277293c1fd8676821b0c641c386bd1245040e40789b7135e26a44b19461120903eea1681f88197) (ReplayFast.packedGroup 6 0xd44f6806307460e24002805702020844042804f11150216434802c80af001401a809b121a018c01ec491006f199405f85ee806b00d400283a5010e0f7c03183a3071227b401b8101007a013e38987150eea462c8cc804f21fa05cc7ff404f8b5e43fc29d90012ab2155402788ed07c218640d14037806e015c7d78cf71f4614ec9b9936718421f3c3e9855d0abe3d743ba918b0fbe16241038f4f0a6e09241b5932b0cce0a6414b405793da00f438a919926d6015c743403da2e2061c9ce888b076209447648e74806f27b47d691211d2243f46e1845f273a15742b1855f0e261c5c814877523161f7c2c48207007a3ffa01ac087074a0f6c02e806107460e248e089ed034200d46888fb71fb2393c1c180370ed21db44a685870eea462c3ef8f610aba157c2c482071ea600f6016864306d64cac44f86670c060a5a01ad1c1006a00f47a8881b1c7d00f68e08711274a0ec401e80370f9e1f4c725918b0fbe0a4436c8e43010a39020d0c087074a27b41c491c100c60e8c00581a10b5e3ee401e853b06a23d540d98769009e18643ba918b06d607cc1f081a3851e0b2a0d0c389074a021c00591c100c60e8c7db8fd91c9e0e0c3b48f53030b1dd48c58173809e15041b581f307c20a3c24882ca822330742d78c7c821f55642d790fd06d63ffa080c94f1f5d002e1c4800b238213aa023c211008d005e00b88ac808f011c1d2926507920f44000824703da0a3418c8c3703aa028c24483ec814b0d844e84077814a29dc608807701ff565404640779822029453b809715de27ac0d6879f0ec21d8c3d6870501aa565462593d5188a12ec0598b8b010630fc23984010bf611441ad80768107073c244810f2a760c7c088810900aa010404140a581fe029408e8c1117fe0adc1858b8a81ff029408e81ad17ea03fc5778c1117fe08ac3b086fb205a036c61f8101025711d4a9f40ff814a047440288f6814b04ac23795a101aa2bbc4f581ad18221e7c3ae8325038a4f5462281411682029431980ff02022f3c8168c3e825727ac0e281ad02e62fd460886cd0f3e04ac46e8761187e1bec0c28bcf01ba519c5c5417393d606b40028c110d9a1e7c095876301aa1d6c9ea8441085e1a746224167900a105a0b2c0dd056e11d40d1412f9f523f34530839903590356112892281a3140ca2f40cd876e0a8a042c0850a2d02a605f80f2811700e43138cea80ff0c5c33e8fdc80ef0354163869d02261efc3b282d080d714dc7cb842f012901a651180971531015e21490fe809b47047c5404b8d52001201acf8d00121cfc2788586802f06b428a82b10689003e03f8056801300dc4624005800e42147f2853d00163dfc1608017006a00841348055275a32440b189271cc604bc389871b0e321c5c8c586ed0eb21f7c28090870b5e08c400282a1236a162483e901709ee15742af86c3040e34d40d082c704e6059c235830912420024007806b00d207240f9804d011500d60038017210a3f9429e800b1efe0b040d685af210e00d4025805520f601dc38987150eea46643de836d0e120fe422481d30a0200a203bd39d042a398a01ac007210a002c0d680171efe0b0464880651cc600c49ce87130e36468c3768e630b5e421c10590170d0600d41e5821321064e1483440359a5241f200bc00b210a016c02f81cf012e005c0d685af210e1404105821300ee13b427490690d5613640894017839e56540108269275a076c2448d1f015a13fc28580cd01a2143c0c0400ba10a021c84385af07123dfc1608fe5274a10a43e98e630fbe08242319016800f005c01a800701520f24014847b01520f14005804324ca0592005c0a900520e241d0805d078a05cc7c58f8100164dca0b9c1731cde399473685af26e607743e94173ab2210a4389908f0eea3fac239864282cb00a4381853f055a10a421a90ba821b093c00040a98152059401480bb005e0e241d0810d1f06426c2148e66821b075c0868f8b0e1a3e020b2c0290e0614fc0868b7c815318641e880292b724f9c61984e309c2069c3558209042200041778a64800f005c0038029017605cc054838121360e7421481ad1cce018c05d8381005205941e88cfe82cb0e8454683d109162562054c017079202a2058c3c519fd02a6054817300520f1405881ad00ba05945b484290fa639b40eec7df08c6395c0428437083e058c21d8e6882cb39bc859959108be1c5c2b187df203a135c1038000816300a41ce80b0815305cc01485af078a02a4058c3910ef6423a054c02901760d742d78feb1cde564438987750e361bb48c585a90a521dec847864326560dac22680a907f231d4375809300d605940584173800e00a47c18f8b073a2da4005c7cf23161dd405d84eb1f160e740d683a11f02002c2b18f5900ba010c7a5889f02e60dac1478f8507c2081c100892480174d9c7c54007805202ec2b0800709d63e2c28e839d00160e741d4886f1f0214ec39e854f0f061f3c1d7877500121ef20ebce6f081a3992005c3a10359001e014800b021a39bc00390bb07a210d485940078052002c0868e6f0a52001c8d083d1216619bc35a410d8a520c9a003c5290fb61f848d1871d025e45c40b1800727da0f8c847400b8b5e0e7400593fe806b04340eb8035078a42cc2218a6b02c500d60eb85af074a4c7c0d6839307920f1401a85071cca)) (q (ReplayFast.packedGroup 6 0x203c0d6800d174e025c55b8305025600945cc8319012e2adc0068ba727aa2bdc5cf4025839e12248d5837d0dc2016c012805f0992113a095c00d174e025c55b880f14f62d8a083d595100a0c649ea800d174e28fc55b8161173d040e07c89b28203100405340f9820603e440781010311040e081800d136d040e07c880f0206041c4d886d30922323a083c10301f2203caca8c730312258c0b0897a820703e44078319104a258c00686d3136e47a40c493d512f605844d840f98d92041c00689b701f226bc08189ab063215349ea89b108ee17ec30c9461097210043d792f68207041c07c800d0c3204ac24981028257041c00689b72b4225ec0c492fd044d03e608386190256121424489ab12c615340c4942d038e03e2095c107001a26dc30c94612b4225ec4738189097e15bc97e89632b72130c07589b0814f1ea43da80a6820f0fec30c8143020e06240aa814327aa04ac006815100c628f40dc8a0914762bdc52141518daa2acc5ce8161172d050e095800d07f22e545c68143099e130c5588b8f15ee0c140c4414382560fe45c684a3102e062436a8a38825700341fc86190256128c5ca8485031256845588143171e130cadc92fd1471050e923875f0fce229a095c3fb0f56041e9ea8b8503120fec006807702aa20dc55784bd28e60b4a080c10102d656540aa81c907f200340838a430372282451c8a3d24321eac323876314761d6c3cc4107860e05ac24880872b2a05541fc83fb001a041c5ca8abb0f56036c6378f3d0b5e0542083c10102d6124404386d302aa0fe41fd8107028605842d78ab10f562acc23a8401025645420b5d59502aa0fec0068a37155e01dc08081611709055640280970d9a0c941fc800d101e0554ad0816b08de12142d785a902e617ec36a800d148628e42e993d50d6e191c51e4173901e2e7451d892d28c248420b5c80f012e1b3400695a108de12140b58a431472174c51d93d50bf6306451e416b901e1b34aa5875f0fce1edc0068b9d171a4f54a3095ad172d055640780970d9a0c941fd800d146e0c6404680772a9656849ea875d0ebe2e143f3864702aa16ac2d784e50c3656b20aac46f101e0034a39921082a303d40068b8b172a2aec24887ab01b631bc79d414387f20fec083816115622abc36984910f562acc23a8401229e04aead286390b71041e55a8b85171e491c06d81050f561d840ce8b970df604aa080d3d509864b5425140f9901e00344db846f28c2552203dc05b09a901cea84900308ba08e420a400d832e1334900837f25d21b440068197099a02ac039891925da491407a9295035606a407c859307ae1a8c34a88e1250a01ec1e183f30ba20404154933482030a9c519818081f302ac11983c724cd01ce2cb83de801b165c167929503562464266819700e61b4416e831d0bc617ac34a9285001a0c4c3d982e70be5034e1e993e480e71b44262831d0ca6499a026c01d0099019e16587ab01c5013615a8087071217bc00195a11232282c1da8001005a02142d780f8803b28cc07192e91862015c50582cb27aa12fc026806100ba13240338087146627142f7868b07b607d41d4801d23c21914399872d0eb61d743e29247111101360718c3125d228cc1a98833116a0132033c20901361ba202bc78911ea2a42026c1d901c605440aa890c803f000c01a801f00370e840018035009a094407b801b08321492027ceb904e23f6a026c04d000600d40a2863f009e3ae421e8fda809f203c144828d0742000c043804f1d7610947e4830f01a64cf4953820c809f0a241d0803b000616bc2928419254e018c2f7404d800600d40a2863f00763f4475a8601101e10c47e182890b9a034c1d08003041a4a9ca2f403580760c5c001808700ae143401a838900ce01341d080730a5a013a039c6210b5e1d1c89a404f809e458c0f885d31d3a0ba4083404d8076000c02b8389010e14340338035062e189c2ab804d0a3207c41e88b0480cf019c313822e80cf0c5c117862124b2446a02bc03b00060e2402b8073045e53b418b80668117084410389410e2e49643ef9119222e0a84813407380760c5c001863f101e015c043852d051a084420981e70e2a466418783a105120e240a1832d04420b6c2188b69229d015e02b803b062e000c31f880f05120a340438207061e15b429681e10e2e0b6c3ef895b1e6a0a84768405780760c5c001863f101e0a341c4803900ae08bc033cc051d8d015e0018087087a02042ab80390a5a0c5c1c483a100ae146410883c51d461be48a44057811610f40b5404fa2c6450c1e2825e809b188c313855722920f148b3403d809a001201dc005000600a421084330096021c1c4803b04a2018c02e803d24b23e3201ec251000a0d3c01e8bed24b255847c2403d800a149c92c8041000a3e14722843b29d2019c116403b8006012c002802908420e240648f852382001201ac16302ae078c3118f3a8017026c0bb4003806a0e2402791c1010e0e9404d890d00ba018403183a304120844001863b0076002c01e403b8b5e00f2001c0030059002e1d28087006a002c1048389009e47044f6809b00ba018c1d18fb91eaa3d8c4888fc1079a3f5401d87690e423aec213843b1f9100ee1c4818480073f640398f611f7e158c1e68fd30cde28543fe87db000600ec8cf81ff0a2e55e2027c087074a) (q (ReplayFast.packedGroup 6 0x2c6c589847513ee0be418281a3152a05340fb4125820e027401282b70f3e1d8437d816501ba000c0e484f90c120494589415987f22d1a083c0af0156268c08380250bb6124427c8991020e009415586d3015e02ac4d1815918e625e20acc09d0d9a52cc3af87e70d260682083c4910da602bc05589a3159618fc30484b504ee27cc2e7899b020e264c28481fb029a056404489790b0a2672083c2f9020e0682057c09d0d9a0bcc00680af134612440e0818906360c3c4bc81a300c604fc32482e101f106260578491001a268c0e086d305e60274366802503120c544bc81c301be12740d0cc8f1339062601280af001a268c24881c103460c84324806325de03e425b9598815f0034179809d0d9a2c243af87e7015e062418a831b0346009432485db23ea12dc24f4189801a02bc179809d0d9a2c243af87e70922070496881c90da613e40d08c8f03122a820e0c5cf0c7d062636991ff0922323c00680af013a1b341798b090ec21bec0e480eb031228aa0d0ca95191e03ac58a418981b621b2057c09d0d9a0bcc584875d0e9a1d8c38286d3092213e458d80af154e4b5464791ff096e2d5451880db06c902be179831506362dbc0d1802525562d5204ec09d001a2d6204ec99f0392071451681c11546027417983150636068c0128649056e4b3c3b086fb0e8603742ed81ef04f656645a58b1709722d4410893d5015d02760e08aa3038a28b4331899f039202745ab82bd08fe174c0c48c310346192417c8777051612e42fe8b51031e2c5a0c4cb5708fe00942f8818901ba055c0c890ec813b0714516809d004a037415b81a108ea18245a5409d83822a8c0eb8b170c164ff404e809e83af071451686c7133e075c0d681db88fa568a0ebc1c5145a074e158803a8383071451681c1162e0ac4a1887610df6267c0e9847d2805074e0e28a2d03822c5c0d692fd03a62d5a0e0d2470ec61c143b086fb060a267c0e481d716ae182c1a681c10359075e0e292fd145907160eb8063035a025c0e28aa283af075c05e8b1683af018c0d6959516ae29ec04b8aa283a7124436986c7133e072440291ff191e2a8c5168b51060a036c15887bb093a108c09441c596ae491c3af87e7060a267c0e480eb028e0efc23d8a7b16a22c943508b171106226c01241c1801a2d64aca8a2d01b60eac0ce81268373068c17c83370ebe1f9c1fd81b396722a6c9ea8805167a159459f41aba7aa2ce20d1c1a3164e2c9400681ab152e025c510899307f62c7c59495a1014211bc2428b23016e2c820d5c1ab036628820d5c993164a00345948b1d038203ac59184c3102e06aa0d9c00d16522c740d192fd164d068e00686d31652068c8f48a96813f0734267809f0961068e5928993034606ae1fd8b1e8347264c58e86d30392124464780eb16450686014819102c5067e0128a69032204aa0cdc9510cf503ae92387630eb61c1418284bf0c8e03ac1b28431033501f603e83c51211065e597946f0f4a2cd2007c00f07b5064609b934500064eb20c4cb5906062cca0c3c9a306062652019c00d0065011610880450666054a027c0250be2013c3974181830204aa080c1010fd5061618780248303567c0a140b78ba602da050c4c7001a021c05091e907be4a640c686ab06360934499417f863600920bbc31d004905ce24884f8809f0c5c027416b86762b7a0b0c23f004105565c183551751054e143916f00490546166832a816b09b404a407f80fe3e3405a90bc829f174c4f7414b801a12542f84143850a01bc0124141851203dc012400f87ce003a095c70f02330a340124103801a17c207cc119001a25dc4b480f90256040c4b8895f02821b748e341198232040c4b883ff080213f44b74119823203e44af8969060a040c4b8897500f21b8c095c10312e203e44af84bd023300344bb410381f200344bb81030cee03d408c821c820700344bb80f912be25a4923875d0e5a2584081896707aa07d493d93d512d9040e006897701f2257c4b49247020625d408cc97309864f5496a896d07ea25aa081c75f0fce03e40a3895e81f300344bb812b004a25a418180f91862040c2ed811912e212e4318942d096607aa08cc4c7001a25dc09581030956046207cc00d12ee192407c412b863602844b4800d039a133c32d929912ee064404f896712e2040c0a584b90b3e25d42e98257094a271208cc975020630c44b3802505fa25949ea80a1015f053c0e6811902fe131c0c6819f094e02ba081cc3112ce19240818969064a25cc362896f014220144ba85d30bf6041c4b8929927aa0c6c4b6942d0b361a3c09541078972054c3f8410392d20be407ccc3112cd00960c480f9004a00345d38107156e0c143638b09020500960128107156e00345d38143023a05445cf84c325aa4bf440741518ec61c1418284bd149e0d920a1c02501f2018c51f412b8bf611cca4a4107804a041c639880f0f56025c07c845a820f040c0068107174e0fe45ca410781f204ac4078107012e009408181c918f2568424282f7173104ae6398024820f041c07c8b90820f040c006810707f22e9a083c0f902a9009607c81ad020e203c0128319147e120463c800d174e04ac55b81610ba600345d381030392050c0a84161801a2e9c0aacc310c8105462c68cd6828700345d384b927aa2e7a095ca3f001a4bf45d34025820e) (ReplayFast.packedGroup 6 0x1426e8ad0814350241d4825106ce1c4c3ba800d14961784369860901a602748fb823f004206b492c810f07f215e204ec6350a9215c4330409984a20d9c38d8771001a0a340a0829f04260c3c90083db0986162c04c81cf063e23f441f8c1d09b609d40ad8111004206b204cc28d061e0504629808f0132125c4694099a05a019c277408f912a1b4c27a846480d34964046800480b30164034808f165e11cc23a809c811f016403480af144611fc3048b3480d3016404c8b2b1666265403487ab016501a602c80991656003459b8b33165e023c54c8069100a028459a80b71661023e02c809916562ccc4ca80af1446023c59893d501670fe4596408f80b2003459b84bf165e023c0cb91cf080212443dc81c128d502be02c809900c62caa04ecb352b2a288a04cc05916660fec4ca408f80b2003459b80d7011e2cd4369809900d2288c06f91ff092a2e8405e831f004a2cac0c484c3161e2cbc0d18b3108e20c8a047c0591666265404783fb1655026606b805901ba036c01285bb1531023e02c808f2b422a6406d80631445023e02c800d166e2ccc2378493090a288c59780db016e2a640508b3080b3023c02c80af145e025c094408f81b2018c047846f0166568404e408f8166174c02c806301f20274047951d013228a2047c05901f202cc2e9808f015e16b40c78a2b09720b4c17c8164813b016407c81c9013a281c075813c81b302cc2e98059013a038407780d907f618bc07c87f5012e1d9429940d981de02cc2e98059144a265c09d809719ce03642fe8b1081df02cc02c809d08f628944cb813b012e2a6c07583f903562cf2070c0af01c211ec23981df205a2cea070c2b3016602bc04e80ef0b5a077c04b854d01c22a52077c0b30ba60164047809d01de03e4512854d01c2281c0c78a2b0972053451485fb02022052070c6cd248e0c1407040ef8166025c06c40e18ba61d843af87ef0fce18a435083be81b303644bc80e1248d036604780ef066e0362077c09d024e03863af87e7011e051c06cc0e1034502ce006809d13460494006805900c628c202cc059001a268c04e80af16b60fec5a082bd08fe1b545a78099890a00a202cc09d0166071c057805925fa041a02cc09d0166071c08e808f01b2041415e83fb08fe174c36a8ce70bf217f402c80290132063c54d8485153d026659e8485169101660478a95162a2c4c588831b05ca4a6424280ef013201642474105811e02bc5528b5306361fda06cc09d0166047405786cd01b22a940ac85ad16321e7c0ed8761167e1eb42a28b4d0f5604120acc0af011e05345a6815902cb0c440d14159832a0a520a6c08f28ce400c0d1822305f22c0419b40d98972071c04782bd08fe174c36a825719ce068c2fe8c31153e519c54a40b3838e023c05789a1057a4bf42e989790166267432384b90eee0be4618899281670c6c17280d7120e063c4c8408f815e02cc4968025013a22443b087ef01b200340478979154a2a9c1fd889d15362a7c3d583f91539023e00680b3004a02bc04e808f2b4217c4242819102ca11845a7408f811e053400680d9015e02cc496809d11221d7c3f383fb16820fe40d9408f801a02bc059892d013a22443b087ef004a268c4d089970902023a0a6c00d004a094c17a8c310345036601280af016624b404e88910ec61c1400680d913422d6c10c8b5327aa04161fc8b4481b30034059802501b202bc496809d11221d8437d8407020a268c5a7953116821eac0ac4105a5fa02ce01280af013a04140598079140e0aec07c8a2f17821d7c00687e714621754349813d94564f541fc8a268167041409480b3001a094c012809d12f22a9c1fd85d51536205c25b84c305a62a82059c09d0d9a04140068253004a04a415c83350ec61c1409e814d01662d520a6c00d134602742618817024904f6082800d04a60094094809d0d9a0ae419a875f0fce1754349813d029a26744cc84c307ea205c4cb414d813a1b3415c83350ebe1f9c2ea8693027a0fec0a684c3102e0fe459c414d87f22d0a09ec09d27aa26741fd8347167a1eac5a44129801a02bc04e89a1154a2d6c0e4810787f22d149ea80eb16a5041604b8025015e027415d80f90f3e1d7c3f3800d14620c0c1fd8a25015e00345188a2f013a02842b28a2a815f201404e814d015e049c04e814d039202bc006810529a648643b187050ec21bec08380df097e05c40ce83fb2b2a06645124105804a041c0c381050252062409e4129813a0534057812787f62a6a082c187013a053408380af0d9a11bc0828a9b2b460fdc54a830b037104160a681c9020e02bc92380db020a04a43b0819d027e0ac437d81a3024e0c2c5884187813a05340578187092a0fec5124187830e06263698277159607640d39592830f053408381a3066e18243b1875b2b2a33fc51484c3052a28aa0a6c107029a009440281872b2a03e20c3c979015e265c64e82b113220c2c09ec13d034505360578997020e00340c3814d01f2071c15b92cf0ec21bec0c489790b3e266c06e81ee83130adc64e414d8da602743668097092a495c4bc84c301be176c0e1849d1339041e00680af020d04961fd8076820f01dc4d183fb013902be03181250da602bc0558a310006041c0e488c7191e281c0758a2a824b04940e980030da609dc30484f90c7e02bc0558087013a)))) (q (q (ReplayFast.packedGroup 6 0x412a008c015003204d41f8801d0066009c0118217006e0104012805b0022145c062820522dd008e00e80150032009c011801d0205008e00a8207003a0064019802508a6008c8e08041049e0552011c01d012e0c8416381910082009412782cd004605440aa84d309060e6c80e4027826a0fc40c8803303f247dc05e863f0e4a009c10b8037026a025c0c8804100b600440618229018a06ec2fb4027812e0fa405c8320803300c400c8211003a0094037804a8033006400a8031003a0094025825504da009c90d80351dc2069476d4027803a0094025806f004e0c5a00cc01500620074012804b00de081c05e826d04aa47dc31f81f9091a00cc00c91c103962aac1c28d1f012e47cc37281748033006476d82c7266900c600e8015029601c200ac01d004a314c00a8723000e50a4133825504da014c028800102f60c5c98f853504ba0a8c01a8ee11dba0e544794015803a2e2400a801d004a012c133826d012a00c447c8a51062e072c8168d1f1572150c2654031803a009400a804b04ce09b404a821104aa00c41af80351db63b841cd88f28063314c00a863f003a4e3c16394e5205a00cc012826704da025410380192382072c1c28d1e803338dc78d84831d9d005600a801d0061005600a81a918a600741a48019042204aca728142802b314c00e801500ca0844095814329ca0d24208406f84ce02d2032c015003a00c400cc01d006627b41d891710e361bb46298025069201c400c94e506d201bc10380650126121c68f4065803a0094002816304c2037c72e8863201d00d61a18936802b314c00e8033004a06d40298c91002a08ec0958143042e22f4171902d092e04ac00e80ab0c6e08fc0108166802b007400a8031820601c200ac01d006627b40298065006245c46489409002a00d2049c02506ea23ca038c01d004a050418b86e509dd00d63898775003a00cc1ed83df0c4a00d431b8369095250741f08021035a47040874035803a00940a083170b1613ba00ec03500c601c405d801d006a001caca81350262114c02d807b05aa00dc13e921b03be007401a844b04a201c405d88d50a5a078438991a32b2a04dc07280410e8a1abc1dc80a113dd01c601a806300e2165400e80350b221e4caca8137012e01ec042c213001a1d148bb8c6d1426077c4584071803a00d409a8131001601ea01bc75302f900d600e8041006a000c01d95a1007200dc391807d01e602fc1654037806a000cad08039001a09441c492590076016400e804101e654f401b80bf1416015c03384bf0d8a01344e280d705e60a0c18783e5056a14144ab40398006568402e881100e200e201ac01d256201541f8804104a200d4002800d008e02140718021022a4ff439d827d0d5a00048f48c6c810b02340ef81230a29011e40286da806b0d3c049401d803a018c00e8047006a020629a80032b420e8403e800d007601c419882ca80e3000c1d0807d001a021c25a80b113e606248fb857b040e00044be84fb07f2066c5f24047803a018c00e805d04a20d9c38d8795001a00ec01a8003071249641d38039116a011c46682ca808f021c1c483e127aa1eac1fe95a507d616bc88b8f19084a443a01cc3a7010e292c1a689f323ee1e6c2f0849b06e60f6c03882091145007600e8085039e0d6429a8503015a517c084804708de0a3418781410d4a001caca81df04a2146c0f087190e960c7c1118097023a02ec00686f728d24f5417980a5007205ac04082b3183e308c57b8c2a81032f645ed8af717bd00e61fd854d025a174c0ab80811d4640e401c81b0814b0bcc16284d1014a0fec584837b184a31946338c6b18e2029c3ae40a5825a02944c540ad84a2021400e83590a36078438c874b063e14d40a084ff1a3e56540e7811d000e02ec006828f253608dc15f82c3035e00449f88203011a078438991a3014303542e9808117764c842d783f5111d021600e804318a6502404c9429000e02ec05680a1053e08241e4853503aa02140b640ad808640b493280d106b1028600e804318a6502404c800701c600740218c532812026439180bb001a048c24b932529ba03540a7822081330de4932823d00d1024e0109258803b16ec00e408f839e0a343698495017a17a4246810913e6060413b8508810b11e49fe40758ca20f62034c08f028100be00686d30c1216da00ec25106ce1c4c3ba80750286007401f8215013600bc03480551922242c0e7831f021606dc06780ad095d01a601081ad24b201a41d6810e805f00fc00682512b2a314c64880550042004c0d6925900ee145457283050109007604c80750286170c12883670e261dd4006801d2b2a0c7c46888b5042e347c452802107c206b492c810e803b026403a81430b86003404988d100b2050c01783df042e162c69a80af100e007424b804a8127502404c80750286170c00682510c3217a43048419011610fc29c80a127aa028c1e580930c1a1c2a049c3b10e16148c09083fb01f2045c0de8c2d288a024a050c0d527020084306851515ca0c14016408b8da6170c01783df042e130c906869b01a6154c3834075813209441b387190e9600341099201042200bc261808b023a565418f88b52b4a347c01081ad00d201d415f828f03bd022e10989ed061e00341288c53067e028445a80af29ba125c68f8021011502be128902d00ce) (ReplayFast.packedGroup 6 0x849c080a3005f0f2c0594025800e000c64880550041006e0018007008e001c369800318a6502400a8217003618240c0814305c6058200dc60b01760d249fe85730aee046a00ac185000600849008055098600ba005c005007a090403340098292347a003d595001a000c00581ad000e00cc0048111021a013c2d7807e8013002c0018007001a025c180800900e2018400a81de8013017c02d8097039e00340058003000e084450784c90012154422780248013025c0068077035a00cc00a81df00de00142c0834f0012006a00ac09703d2486a005c003000e017c005800d039e0c7c00a810d009e03dc0778037259213fc68f8393007100de086831f006900562468551003e113c07983fb016d003e04a83990009002e02f805b0006001c01981350262003400580370a2e22e48b7400b8006003404b813700be016c0038211141e1324202800b03d20052005c033001e0cf2003d5950016001c0408097000604dc02d80e507e204d401b8a010b22165447d80848017001c09b800a803301bc03286690125002e003804501da084c00181cf00f6016c1f8800b07e2020405480190082020c0af40418ede13fc1f6807d13dd00663b7850309fe0d8c905821b27aa1acca454007800e023c00680070232050c0208003012e0c7c45a84191a3e006402680c30042044a026c02103be037a020c0070232000c9924007ab2a001a00fc6bf0129001e0bb81850426000c18f801f000e02bc99288b52436347c01081ad004f077c08340078266050416d80d10282017c18f8245000e13fc68f80e9078a009c01c839303be03fc05c83ef0a2900e6020805d08620132013c057017a10c4029401f839e084c00180db2536007c008802583be012a008c011072e031200fc00306b2140c29a80c88007018c01c8003004a2172001c087003e00e40018027028602ac07780c68157000c31f80ab01cd018619c8030807300e400fc01f004b000cad0401f810e007c031802700c2040c07d401f803e009200dc251003500561288014813f027c012408f811e0092019c251006500e601c8024822309440c8410f84a2067a04cc0990049040e1288102809f0944027408381060092086c25102950046008812e80e701cc012407b80f60092085c25108cd004e00980248213063c0124107802213aa082c25104d50406128817881f309441c340f5841a0092079c251055d03c612882de81df094437240c181820092076c011028903ae5de802481d3004416b40e784a221aa072c5cb00490386008892e81bf00445fc40dd8022060a06dc1090049036600888b281ab094447c40d1802227d2067ca4b00490326a2f8024818f00440c940c58022214a061c807004902fe5658024817b009400886fc8177177401240b9817e009205bc251257d02d600893f4816700447d540b1846a0092057c27f004902b613e80248153039401240a781ce0092052c0111d4d02862f08024813717a4012409580223e2a049c0111f110206076802480eb0044722407180223df2037c0111f1901ae0088f5880cf00447a5406580223e3a02ec0111d61015e0088eb880a700447e3404d80223eca024c281004901161418024808300447dd403b80223e82018c0111f31007e01d805900c6009c02680bf121a026c013806300b200ec02680bf00c203cc013806300b200ec026801f004e17743458d3501020f6a013c003008200c40fc863f23ee018c03080270422081c0208031004a0114001863f02e618240248315031a4cd4ad280e8809300440018031008205cc103804500c201748fb81f9064213240df872703250116001863f0a6a0d340248074806301040318045000600c401d40458206007a020c2070422000c01d840900c6011402082830c7e014c204830f063a0bcc054801101ae17bc15a8a0b00ae27140338a610d8a04fc1ef8957096e0eca029c27d00060a0c31f87230076010400183bb019a01f4165404580720112024c0030161011600f827f00c6000c01d804500ba0e9c024837100224f54ad2819280930a9416540458102007a01ac01102de0502011c25103220baa00ec251082d006e0088211001a0c8410385f128e60b1c7ee8fb11eca19ac72940158322003419082070092005200cc01100d500560e782f109d1004600e8025002200ec00a806f04ce000412a800300ba0064064801b0046413c210904c803701740e880c709e5006600e80250076099c000826f0712144c00e8025007601bc020826700020e2434580192382008a00cd39b109e1c9200ac0110076000c00e8211002a006400d806300630094764840b14a1006e00e8025007609b412a80870712006c0c580308033004403180150022000c108801d003203d476492ee80330074012803b04da09540438389003200c61a58035085238c200cc0030c7e00740fc886a802b00440318031002a007401280110076000c528804516e2006463f404580820074012824f059900c60088063003a005400880030c7e07e48fb8041004f192c078801925de0fa200cc4ad03a100561088011000600ec00e802504da0e2400a91c11e32189c78a4015a38238dc78c88bf1d8500460088043003a009400a88d5000e099c08682cc802b004400e8025000e4c9418b4011802a007400c80112b2a040c0224023803a0094002826704aa)) (q (ReplayFast.packedGroup 5 0x4c05680168027000c008800f003600240038013015e005e1a794090086001406681de802705fc0c2800f000600340048077028218fc0768223004d003e0088007001d00460018009001a01dc00380110026005c0128019000a00a421c8065005253741f892b1085a01442ec8531003d0066012801700260044004800303be00640e680a7021201cc06e8049022a13cc04f40198006002401281df002e004c0088059035a16740068077000e00ac02490030032044c52480fd0b620af4604809118150066018802d0c4e0062015c1df00ee054c0758223022600c401d8623004f303c5f9836115d9009600b80070006011a00bc0110096004c0a180110012000c00b81df0186000c0ef8143001a40b4030811305ca46e406340178c12106406340138022000c0048059000e06140bf8013008a005c00280290872019200bc045035a167400b80ed003302346074017808a035c03c82f3035a003403b86c509f218f428f85f90d3e1c043ae8cff243212dc3c38ad6802700440258013000600240ef8011002e02bc63f82a30352130c03980c6802f40b401a40138022000c003860918a603d40634011800600340048077000e004400983f10982005c6038005012a024c00f8521041608540358075097e4d1a00bc003001a002403b8213008a02b400c82a303bd004e0088003000e002400981430256170c00b401f80e2024c337806e802f06b4006849711a240b401340138022000c0038009035a084c60381068023000c00380470c12000c0038c5301ea037c00880070006314ca04801f007e0a741048143025600ac648805501121b4c004800d23d2004c00b401f802204ac050809b02861824003800318a603d43699409001a002403b808b23d2082c21f802f01464e0428a8ae5060a0362008c0070006314c3699409001a08441098185019e01a4050920107b6130c069809c8013000c003800900220094340810b003d00960048007002200941a7810b0009009600880090043001c00186d30222314ca048043263e225414e821e802b003400a401180060024008800700361c8c00f80e3205a2a1405a401b817e0d6200ac12b0a6a0302008c0070012003e0078003069e083c002400f8086000ca048c53008e0262004c00700060044004801f067a006c08540098012000c0038011001e10445284009800600443048021001a002409c4011800e000c00a8011001a007c19e80550036324495880e300c2050c0588abd1226274a008c0150006084c008401b8da611b200ac003000e005424b902d01c6003a00ac003000e011c012801b002a000c0038c530c1204ac07a80a1087e) (q (ReplayFast.packedGroup 3 0x1ac0368383143a1da40ae919f04b6283a005c00108de002c087810300060004005846f021e04440a18009001a001c31a801d0046003c6298168801f000c9fe8c908017000408880030066003400481ad000e002c45c80d501c201fa005c00b00420002005c2070422000400180330012001c00580d5000a01d4035806f00da149c50e815d0209002e000811104220ec430480350c6a1824001800d0002052468f8c510da61864004800718a6002c0fe828f06be032c3d180f1062a169407c83e100ba115405240018006003400480770022003c00d80130002005446a80ed023e303a009c0030022003c00d8009000e) (ReplayFast.packedGroup 2 0x1c001800d001201dc0008033001603540088003001206b40068077000200cc003800b01aa0012005c00b00060004019800d001201dc00384f903fa003c008c101003d003e00180010016001c00484f903fa06b40068077006600160378581000a15fc108820700ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34152 : (runProg 6 (evenMask 217) (s34152,get4 s34152 0) p34152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h68 h84 h86 h88 h102 h104 h106 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7360 u83 83),(R u1 Z3 1)⟩,⟨(R u86 Z1057 86),(R (R Z4901 u72 72) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2084 42),Z5700,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3036 63),Z6667,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4158,(R Z7647 u92 92),(R u65 Z237 65)⟩,⟨Z1324,Z5035,Z1324,Z1324⟩,⟨Z2262,Z5935,Z2262,Z2262⟩,⟨Z3210,(R Z6989 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z519 15),(R Z4532 u96 96),Z7740,(R u15 Z519 15)⟩,⟨Z1512,(R Z5191 u120 120),Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z6202 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,Z7120,Z3451,Z3451⟩⟩,⟨⟨Z709,(R Z4758 u72 72),Z709,Z709⟩,⟨Z1813,Z5543,Z1813,Z1813⟩,⟨Z2764,(R Z6455 u92 92),Z2764,Z2764⟩,⟨Z3661,(R (R Z7229 u82 82) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3967,(R Z7433 u92 92),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z4954 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2138 42),(R Z5741 u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3086,Z6699,Z3086,Z3086⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4330 u87 87),(R Z7673 u92 92),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1364,(R Z5097 u87 87),Z1364,Z1364⟩,⟨Z2319,Z6066,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7034 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z577,Z4586,(R Z7766 u116 116),Z577⟩,⟨(R Z1549 u96 96),(R Z5448 u87 87),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2544 49),(R Z6242 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7140,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4811 u72 72) u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u68 Z1848 68),Z5579,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2846 127),Z6514,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R Z7247 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4042 u72 72),(R Z7573 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1273,Z4977,Z1273,Z1273⟩,⟨(R u42 Z2154 42),(R Z5780 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6902 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u120 120),Z7689,(R u1 Z426 1)⟩,⟨(R Z1416 u20 20),Z5117,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6102 u82 82),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3264,(R Z7057 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4692,Z7807,(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5472 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6298,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,(R Z7167 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z760 15),(R Z4833 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z5606 u96 96),Z1917,Z1917⟩,⟨(R u113 Z2946 113),Z6555,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3746,(R Z7270 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4102,Z7626,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1296,(R Z5004 u96 96),Z1296,Z1296⟩,⟨Z2229,(R Z5854 u120 120),Z2229,Z2229⟩,⟨Z3175,(R Z6971 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z480,Z4468,Z7719,Z480⟩,⟨Z1483,(R Z5146 u96 96),Z1483,Z1483⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6158 u116 116),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩,⟨⟨Z682,(R (R Z4736 u72 72) u87 87),(R Z7846 u116 116),Z682⟩,⟨Z1772,Z5511,Z1772,Z1772⟩,⟨(R u49 Z2706 49),Z6410,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,(R (R Z7199 u82 82) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z4858 u72 72) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨Z2995,Z6599,Z2995,Z2995⟩,⟨Z3817,(R Z7331 u83 83),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R Z7390 u83 83),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4907,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2090 42),(R Z5711 u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3050 127),Z6674,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,Z4170,(R Z7651 u92 92),Z247⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5048 u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u112 Z2275 112),Z6030,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3220,Z6993,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4544 u96 96) u120 120),Z7747,(R u79 Z539 79)⟩,⟨(R Z1521 u22 22),(R Z5421 u87 87),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2530 113),(R Z6214 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7125 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z716,(R (R Z4765 u72 72) u120 120),Z716,Z716⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6474 u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3668,(R (R Z7234 u82 82) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3994 u72 72),(R Z7450 u116 116),(R u65 Z30 65)⟩,⟨Z1242,(R Z4960 u87 87),Z1242,Z1242⟩,⟨(R u42 Z2142 42),(R (R Z5750 u96 96) u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3092,(R Z6707 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4358 u87 87) u120 120),(R Z7677 u92 92),(R u15 Z320 15)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5102,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z7040 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z588,Z4630,Z7775,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5453 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6254 u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,Z7147,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4815 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u40 Z2862 40),(R Z6523 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3716,(R Z7252 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R Z7577 u92 92),(R u65 Z70 65)⟩,⟨Z1283,Z4981,Z1283,Z1283⟩,⟨Z2189,(R Z5787 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4420,Z7695,(R u65 Z441 65)⟩,⟨Z1452,Z5126,Z1452,Z1452⟩,⟨(R u102 Z2382 102),(R Z6122 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3269 63),(R Z7067 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4700 u120 120),(R Z7816 u116 116),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5494 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2655,Z6311,Z2655,Z2655⟩,⟨Z3582,(R (R Z7175 u82 82) u83 83),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4838 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),Z5612,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),Z6562,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,(R Z7281 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4118,(R Z7633 u92 92),(R u1 Z195 1)⟩,⟨Z1300,(R Z5010 u96 96),Z1300,Z1300⟩,⟨(R Z2238 u111 111),(R Z5861 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3194,(R Z6976 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z496,Z4484,(R Z7724 u116 116),Z496⟩,⟨Z1494,Z5152,Z1494,Z1494⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6167,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3372,(R Z7107 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z689,(R (R Z4740 u72 72) u96 96),Z7851,Z689⟩,⟨Z1787,(R Z5521 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z6430,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z7216 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z934,(R Z4866 u72 72),Z934,Z934⟩,⟨Z2019,(R (R Z5660 u96 96) u120 120),Z2019,Z2019⟩,⟨Z3006,Z6615,Z3006,Z3006⟩,⟨Z3854,(R (R Z7339 u83 83) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,Z7412,(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4911,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2122,(R Z5716 u96 96),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z6682,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4184,(R Z7658 u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,Z5056,Z1343,Z1343⟩,⟨(R u112 Z2285 112),(R Z6038 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3225,(R Z6998 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),(R Z4552 u96 96),Z7757,(R u79 Z550 79)⟩,⟨Z1532,(R Z5433 u87 87),Z1532,Z1532⟩,⟨(R u113 Z2534 113),(R (R Z6221 u82 82) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7129,Z3467,Z3467⟩⟩,⟨⟨Z721,(R (R Z4800 u72 72) u87 87),Z721,Z721⟩,⟨(R u40 Z1823 40),(R Z5563 u120 120),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6487 u92 92),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3691,(R Z7238 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4008 u72 72) u96 96),Z7467,Z35⟩,⟨Z1259,(R Z4965 u87 87),Z1259,Z1259⟩,⟨(R u42 Z2146 42),Z5763,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3096,Z6888,Z3096,Z3096⟩⟩,⟨⟨(R u40 Z357 40),Z4370,(R Z7681 u92 92),(R u40 Z357 40)⟩,⟨Z1400,Z5107,Z1400,Z1400⟩,⟨(R Z2344 u111 111),Z6086,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3252 127),(R Z7044 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u68 Z593 68),Z4648,Z7787,(R u68 Z593 68)⟩,⟨Z1619,(R (R Z5459 u87 87) u96 96),Z1619,Z1619⟩,⟨(R u113 Z2572 113),(R Z6270 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3540,Z7159,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),(R Z4821 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R Z5595 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6535,Z2912,Z2912⟩,⟨Z3724,(R Z7256 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4076,Z7584,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,Z4989,Z1288,Z1288⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨(R u127 Z3152 127),(R Z6915 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4430,(R Z7702 u116 116),(R u65 Z450 65)⟩,⟨Z1465,(R Z5135 u120 120),Z1465,Z1465⟩,⟨(R u112 Z2390 112),Z6131,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7076,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4708,Z7835,(R u79 Z656 79)⟩,⟨(R Z1735 u38 38),(R (R Z5500 u87 87) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2669 u20 20),Z6334,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3593,(R (R Z7179 u82 82) u83 83),Z3593,Z3593⟩⟩,⟨⟨Z811,(R Z4847 u72 72),Z811,Z811⟩,⟨(R u102 Z1968 102),Z5626,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u42 Z2971 42),Z6571,(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3794,(R Z7286 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4136,(R Z7638 u92 92),(R u1 Z211 1)⟩,⟨Z1304,Z5016,Z1304,Z1304⟩,⟨(R u42 Z2244 42),(R Z5872 u120 120),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3198,(R Z6980 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z506,(R Z4502 u120 120),(R Z7730 u116 116),Z506⟩,⟨Z1499,Z5166,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,(R Z7112 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z694,(R Z4746 u72 72),Z694,Z694⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z6442,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7221 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R Z940 u20 20),(R Z4882 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5669 u120 120),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3014 u106 106),Z6626,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3861,(R Z7344 u83 83),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R Z7429 u92 92),(R u65 Z21 65)⟩,⟨Z1141,Z4919,Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R Z5730 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z6687,Z3071,Z3071⟩⟩,⟨⟨(R u86 Z281 86),(R Z4318 u87 87),(R Z7663 u92 92),(R u86 Z281 86)⟩,⟨Z1350,(R (R Z5091 u87 87) u96 96),Z1350,Z1350⟩,⟨Z2295,(R Z6054 u92 92),Z2295,Z2295⟩,⟨Z3229,(R Z7013 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z557 79),Z4570,Z7761,(R u79 Z557 79)⟩,⟨Z1536,(R Z5441 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R Z6227 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7134 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4805 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1830 40),(R Z5574 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2806,Z6498,Z2806,Z2806⟩,⟨Z3697,(R Z7243 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u72 72),(R Z7487 u116 116),(R u1 Z43 1)⟩,⟨Z1265,Z4971,Z1265,Z1265⟩,⟨(R u42 Z2150 42),Z5774,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3118 u116 116),Z6895,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4398,(R (R Z7685 u92 92) u116 116),(R u1 Z414 1)⟩,⟨Z1407,Z5113,Z1407,Z1407⟩,⟨(R u42 Z2354 42),Z6094,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3257 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u68 Z609 68),(R Z4684 u120 120),(R Z7795 u116 116),(R u68 Z609 68)⟩,⟨(R Z1630 u24 24),(R Z5465 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z6286 u83 83),Z2594,Z2594⟩,⟨Z3555,Z7163,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4827 u72 72) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),(R Z5600 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2930 49),Z6547,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3737,(R Z7263 u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,Z7592,(R u65 Z129 65)⟩,⟨Z1292,Z4997,Z1292,Z1292⟩,⟨Z2218,Z5831,Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z6936,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,Z4450,Z7707,Z471⟩,⟨Z1471,(R Z5140 u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6147,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z7096,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4728 u120 120),(R Z7841 u116 116),(R u79 Z660 79)⟩,⟨(R Z1762 u106 106),(R (R Z5507 u87 87) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2673 u20 20),(R Z6402 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3602,(R (R Z7190 u82 82) u92 92),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4853 u72 72) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5640 u120 120),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2983,(R Z6590 u116 116),Z2983,Z2983⟩,⟨Z3800,(R (R Z7290 u82 82) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4146 u96 96),(R Z7642 u92 92),(R u65 Z226 65)⟩,⟨Z1308,Z5030,Z1308,Z1308⟩,⟨Z2252,(R Z5907 u92 92),Z2252,Z2252⟩,⟨Z3202,Z6984,Z3202,Z3202⟩⟩,⟨⟨(R Z510 u106 106),(R Z4514 u96 96),Z7736,(R Z510 u106 106)⟩,⟨Z1504,Z5171,Z1504,Z1504⟩,⟨(R u49 Z2521 49),(R Z6194 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3433,(R Z7116 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z702,(R (R Z4753 u72 72) u87 87),Z702,Z702⟩,⟨Z1808,(R Z5537 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6447,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R Z7225 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z1038,(R Z4893 u72 72),Z1038,Z1038⟩,⟨(R u40 Z2040 40),Z5686,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,Z6658,Z3018,Z3018⟩,⟨Z3868,(R Z7352 u83 83),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7361 u83 83),(R u1 Z4 1)⟩,⟨(R u86 Z1058 86),(R (R Z4902 u72 72) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2086 42),(R Z5706 u120 120),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3037 63),Z6669,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4160,(R Z7648 u92 92),(R u65 Z238 65)⟩,⟨Z1333,Z5042,Z1333,Z1333⟩,⟨(R Z2267 u48 48),Z5939,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3214,Z6990,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z529 15),(R Z4534 u96 96),Z7742,(R u15 Z529 15)⟩,⟨Z1513,Z5192,Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z6203 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z7122,Z3452,Z3452⟩⟩,⟨⟨Z710,(R Z4760 u72 72),Z710,Z710⟩,⟨Z1814,Z5545,Z1814,Z1814⟩,⟨(R Z2774 u38 38),(R Z6462 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3663,(R (R Z7230 u82 82) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3974 u72 72),Z7434,(R u65 Z26 65)⟩,⟨Z1235,(R (R Z4955 u87 87) u96 96),Z1235,Z1235⟩,⟨(R u42 Z2139 42),(R (R Z5744 u96 96) u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3087,(R Z6702 u116 116),Z3087,Z3087⟩⟩,⟨⟨Z300,(R Z4338 u87 87),(R Z7674 u92 92),Z300⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5099 u87 87) u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2321,Z6067,Z2321,Z2321⟩,⟨(R u63 Z3239 63),(R Z7035 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z581,Z4588,(R Z7767 u116 116),Z581⟩,⟨Z1553,(R Z5449 u87 87),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7142 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4812 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u68 Z1853 68),Z5580,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u127 Z2849 127),Z6518,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3707,(R Z7248 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4044 u72 72),(R Z7574 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1274,Z4978,Z1274,Z1274⟩,⟨(R u42 Z2155 42),Z5781,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6904 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4416,Z7692,(R u65 Z434 65)⟩,⟨(R Z1418 u20 20),Z5121,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z6103 u82 82),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3265 63),(R Z7058 u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4697 u120 120),(R Z7809 u116 116),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5483 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6302 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,Z7169,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4835 u72 72) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5607 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z6557 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3749,(R Z7278 u82 82),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4104,Z7629,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1297,(R Z5006 u96 96),Z1297,Z1297⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨Z3177,(R Z6972 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z486,(R Z4470 u96 96),(R Z7720 u116 116),Z486⟩,⟨Z1491,(R Z5147 u96 96),Z1491,Z1491⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6159 u116 116),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3326,(R Z7104 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z685,(R Z4737 u72 72),(R Z7847 u116 116),Z685⟩,⟨Z1773,(R Z5518 u120 120),Z1773,Z1773⟩,⟨(R u49 Z2707 49),Z6411,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7200 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4862 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z1978 40),(R Z5653 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2998,Z6607,Z2998,Z2998⟩,⟨Z3823,(R (R Z7332 u83 83) u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R Z7391 u83 83),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4908,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2093 42),(R Z5712 u96 96),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z3051 127),Z6675,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z249,Z4172,(R Z7655 u92 92),Z249⟩,⟨(R Z1339 u82 82),Z5050,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2276,Z6031,Z2276,Z2276⟩,⟨Z3221,Z6995,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z543 79),(R Z4546 u96 96),Z7754,(R u79 Z543 79)⟩,⟨(R Z1522 u22 22),(R Z5429 u87 87),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2531 113),(R Z6215 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7126,Z3462,Z3462⟩⟩,⟨⟨Z718,(R Z4766 u72 72),Z718,Z718⟩,⟨(R u40 Z1819 40),Z5550,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6478 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3670,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3998 u72 72),Z7451,(R u65 Z31 65)⟩,⟨Z1247,(R Z4961 u87 87),Z1247,Z1247⟩,⟨(R u42 Z2143 42),(R (R Z5751 u96 96) u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3093,Z6710,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z341 79),(R Z4362 u87 87),(R Z7678 u92 92),(R u79 Z341 79)⟩,⟨Z1395,Z5103,Z1395,Z1395⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4638 u120 120),Z7782,(R Z589 u4 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5454 u87 87) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6255 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7149 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z744 79),(R Z4816 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z5587 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2865 40),Z6526,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3718,(R Z7253 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u87 87),Z7578,Z88⟩,⟨Z1285,Z4983,Z1285,Z1285⟩,⟨Z2191,Z5788,Z2191,Z2191⟩,⟨(R u63 Z3137 63),(R Z6908 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,Z7696,(R u65 Z446 65)⟩,⟨Z1454,(R Z5127 u96 96),Z1454,Z1454⟩,⟨(R u102 Z2383 102),Z6126,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),(R Z7070 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4702,Z7817,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5496 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6314,Z2661,Z2661⟩,⟨Z3585,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z785 79),(R Z4839 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1958 102),(R Z5614 u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2956 113),Z6563,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3773,(R Z7282 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4120,(R Z7634 u92 92),(R u1 Z199 1)⟩,⟨Z1301,(R Z5011 u96 96),Z1301,Z1301⟩,⟨(R Z2240 u111 111),(R Z5866 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3195,(R Z6977 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z497,Z4492,Z7725,Z497⟩,⟨Z1495,(R Z5154 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z7108 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z690,(R Z4741 u72 72),(R Z7852 u116 116),Z690⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z6434,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z7217 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z935,(R Z4867 u72 72),Z935,Z935⟩,⟨Z2022,(R Z5661 u96 96),Z2022,Z2022⟩,⟨Z3009,(R Z6618 u116 116),Z3009,Z3009⟩,⟨Z3858,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z7422,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4913,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2125,(R Z5726 u96 96),Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6683,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4186,(R Z7659 u92 92),(R (R Z271 u22 22) u38 38)⟩,⟨Z1344,(R Z5088 u87 87),Z1344,Z1344⟩,⟨(R u112 Z2286 112),Z6042,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3226,Z6999,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z551 79),Z4558,Z7758,(R u79 Z551 79)⟩,⟨Z1533,(R Z5437 u87 87),Z1533,Z1533⟩,⟨(R u113 Z2535 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7131,Z3488,Z3488⟩⟩,⟨⟨Z722,(R (R Z4801 u72 72) u87 87),Z722,Z722⟩,⟨(R u40 Z1824 40),Z5564,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u102 Z2796 102),(R Z6490 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3692,(R Z7239 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u72 72),Z7478,(R u1 Z40 1)⟩,⟨Z1260,Z4966,Z1260,Z1260⟩,⟨(R u42 Z2147 42),(R Z5765 u120 120),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3097,(R Z6889 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4374,(R (R Z7682 u92 92) u116 116),(R (R Z374 u4 4) u24 24)⟩,⟨Z1401,Z5109,Z1401,Z1401⟩,⟨(R Z2345 u111 111),Z6087,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3253 127),(R Z7047 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u68 Z600 68),Z4674,(R Z7788 u116 116),(R u68 Z600 68)⟩,⟨(R Z1627 u24 24),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6274 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,(R Z7160 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4823 u72 72) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6538,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z7259 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4078 u96 96),(R Z7585 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1289,Z4990,Z1289,Z1289⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6916 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4438,Z7703,(R u65 Z452 65)⟩,⟨Z1467,Z5136,Z1467,Z1467⟩,⟨(R u102 Z2394 102),Z6135,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7079 u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4722 u120 120),Z7836,(R u79 Z657 79)⟩,⟨(R u102 Z1750 102),(R Z5501 u87 87),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2670 u20 20),(R Z6338 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3594,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),(R Z5629 u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u42 Z2977 42),Z6579,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3795,(R (R Z7287 u82 82) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R Z7639 u92 92),(R u1 Z213 1)⟩,⟨Z1305,(R Z5018 u120 120),Z1305,Z1305⟩,⟨(R u42 Z2245 42),Z5883,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3199,(R Z6981 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R Z507 u106 106),Z4506,(R Z7731 u116 116),(R Z507 u106 106)⟩,⟨Z1500,Z5167,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6190 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7113 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z695,(R (R Z4748 u72 72) u120 120),Z695,Z695⟩,⟨Z1797,(R Z5532 u96 96),Z1797,Z1797⟩,⟨(R u113 Z2739 113),Z6443,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R Z7222 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R Z941 u20 20),(R Z4889 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5670,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3015 u106 106),Z6627,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3863,(R Z7348 u83 83),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3931 u96 96),(R Z7430 u92 92),(R u65 Z22 65)⟩,⟨Z1142,Z4920,Z1142,Z1142⟩,⟨(R Z2134 u106 106),(R Z5731 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,(R Z6691 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4322 u87 87),(R (R Z7664 u92 92) u116 116),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1355,(R Z5092 u87 87),Z1355,Z1355⟩,⟨Z2300,Z6058,Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z7026,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,Z4572,Z7762,Z562⟩,⟨(R u86 Z1543 86),(R Z5442 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2541,(R Z6230 u82 82),Z2541,Z2541⟩,⟨Z3495,Z7135,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4807 u72 72) u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1832,Z5575,Z1832,Z1832⟩,⟨(R u63 Z2814 63),Z6502,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,(R Z7244 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u72 72),Z7488,(R u1 Z44 1)⟩,⟨Z1267,Z4973,Z1267,Z1267⟩,⟨(R u42 Z2151 42),(R Z5776 u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6896,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4400,(R (R Z7686 u92 92) u116 116),(R u1 Z415 1)⟩,⟨Z1410,Z5114,Z1410,Z1410⟩,⟨(R u42 Z2355 42),Z6095,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3259 127),(R Z7051 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4686,Z7796,(R Z614 u92 92)⟩,⟨(R Z1631 u24 24),(R Z5467 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6287 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R Z7164 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4828 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z1905 102),(R Z5602 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),Z6550,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3738,(R Z7264 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4092,Z7596,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1293,Z5000,Z1293,Z1293⟩,⟨Z2219,(R Z5835 u120 120),Z2219,Z2219⟩,⟨(R u127 Z3164 127),(R Z6943 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4458 u120 120),Z7708,(R u42 Z472 42)⟩,⟨Z1473,(R Z5142 u96 96),Z1473,Z1473⟩,⟨(R u112 Z2492 112),Z6150,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩,⟨⟨Z669,Z4730,Z7842,Z669⟩,⟨Z1765,(R Z5508 u87 87),Z1765,Z1765⟩,⟨Z2700,(R Z6403 u92 92),Z2700,Z2700⟩,⟨Z3613,(R Z7191 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4854 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5644 u120 120),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u42 Z2984 42),(R Z6591 u116 116),(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3810,(R (R Z7291 u82 82) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4148 u96 96),(R Z7643 u92 92),(R u65 Z227 65)⟩,⟨Z1311,Z5031,Z1311,Z1311⟩,⟨(R u42 Z2256 42),Z5911,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3203,Z6986,Z3203,Z3203⟩⟩,⟨⟨(R Z511 u106 106),(R Z4522 u96 96),Z7737,(R Z511 u106 106)⟩,⟨Z1506,Z5178,Z1506,Z1506⟩,⟨(R u49 Z2522 49),(R Z6195 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3434,(R Z7117 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z703,(R Z4754 u72 72),Z703,Z703⟩,⟨Z1809,(R (R Z5539 u96 96) u120 120),Z1809,Z1809⟩,⟨Z2750,(R Z6450 u92 92),Z2750,Z2750⟩,⟨Z3647,(R Z7226 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z4895 u72 72) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2049 40),Z5693,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3024 63),Z6659,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3873,(R Z7356 u83 83),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7369 u83 83),(R u1 Z5 1)⟩,⟨(R Z1075 u87 87),(R Z4903 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2087 42),Z5707,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3045 127),Z6670,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4166,(R (R Z7649 u92 92) u116 116),(R u65 Z239 65)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5045,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u112 Z2273 112),(R Z5943 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3215,Z6991,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z530 15),(R Z4536 u96 96),Z7743,(R u15 Z530 15)⟩,⟨Z1516,(R Z5418 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R Z6210 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7123,Z3456,Z3456⟩⟩,⟨⟨Z714,(R Z4762 u72 72),Z714,Z714⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R Z2775 u22 22),(R Z6470 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R (R Z7232 u82 82) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3978 u72 72),Z7445,(R u65 Z27 65)⟩,⟨Z1236,(R Z4956 u87 87),Z1236,Z1236⟩,⟨(R u42 Z2140 42),(R Z5745 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3089,(R Z6703 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z308 15),(R Z4346 u87 87),(R (R Z7675 u92 92) u116 116),(R u15 Z308 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5100 u87 87),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z7036,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z586 u4 4),Z4626,Z7768,(R Z586 u4 4)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5451 u87 87) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6250 u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,Z7144,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z741 15),(R Z4813 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u68 Z1859 68),(R Z5584 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6519,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3708,(R Z7249 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4046 u72 72),(R (R Z7575 u92 92) u116 116),(R u65 Z66 65)⟩,⟨Z1280,Z4979,Z1280,Z1280⟩,⟨(R u42 Z2156 42),Z5782,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3124,(R (R Z6905 u82 82) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4418,Z7693,(R u65 Z437 65)⟩,⟨(R Z1420 u20 20),(R Z5124 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u112 Z2377 112),(R Z6106 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3266 63),(R Z7062 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4698 u120 120),Z7811,(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5486 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6306,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7171 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z763 15),(R Z4836 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),Z5609,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),(R Z6558 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,(R Z7279 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4110 u120 120),(R Z7631 u116 116),(R (R u68 Z189 68) u72 72)⟩,⟨Z1298,(R Z5007 u96 96),Z1298,Z1298⟩,⟨(R Z2236 u111 111),Z5856,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3190,(R Z6973 u92 92),Z3190,Z3190⟩⟩,⟨⟨Z488,(R Z4472 u96 96),Z7721,Z488⟩,⟨Z1492,Z5149,Z1492,Z1492⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6163,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3327,Z7105,Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z4738 u72 72),Z7848,Z686⟩,⟨Z1774,Z5519,Z1774,Z1774⟩,⟨(R u49 Z2718 49),Z6414,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7201 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R Z888 u20 20),(R Z4863 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2015,(R Z5655 u96 96),Z2015,Z2015⟩,⟨Z3002,Z6610,Z3002,Z3002⟩,⟨Z3830,(R (R Z7333 u83 83) u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7397 u83 83),(R u1 Z11 1)⟩,⟨(R u86 Z1110 86),Z4909,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2109,(R (R Z5714 u96 96) u120 120),Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R Z6678 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z258,(R Z4178 u120 120),(R Z7656 u92 92),Z258⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5054 u120 120),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2277,(R Z6034 u82 82),Z2277,Z2277⟩,⟨Z3222,Z6996,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z544 79),(R Z4548 u96 96),Z7755,(R u79 Z544 79)⟩,⟨(R Z1525 u22 22),(R Z5430 u87 87),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2532 113),(R Z6218 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z7127,Z3464,Z3464⟩⟩,⟨⟨Z719,(R Z4767 u72 72),Z719,Z719⟩,⟨Z1820,Z5560,Z1820,Z1820⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6482 u92 92) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3689,(R (R Z7236 u82 82) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u72 72),Z7459,(R u65 Z32 65)⟩,⟨Z1256,(R (R Z4963 u87 87) u120 120),Z1256,Z1256⟩,⟨(R u42 Z2144 42),(R Z5752 u96 96),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3094,Z6711,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z344 79),(R Z4366 u87 87),(R (R Z7679 u92 92) u116 116),(R u79 Z344 79)⟩,⟨Z1397,(R Z5104 u96 96),Z1397,Z1397⟩,⟨(R Z2342 u111 111),Z6082,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3249 127),(R Z7042 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u4 4),Z4642,Z7783,(R Z590 u4 4)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5456 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6258 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z7151,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),(R Z4818 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z5588,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,Z6530,Z2870,Z2870⟩,⟨Z3719,(R (R Z7254 u82 82) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,Z7582,(R u1 Z102 1)⟩,⟨Z1286,Z4986,Z1286,Z1286⟩,⟨Z2198,Z5823,Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R Z6912 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4426 u96 96),Z7699,(R u65 Z447 65)⟩,⟨Z1455,Z5128,Z1455,Z1455⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6127,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u63 Z3273 63),Z7071,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4704,Z7833,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5497 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6326,Z2664,Z2664⟩,⟨Z3589,(R (R Z7177 u82 82) u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4841 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u102 Z1959 102),Z5615,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2958 113),Z6566,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3774,(R (R Z7284 u82 82) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4130 u87 87),(R Z7635 u92 92),(R u1 Z200 1)⟩,⟨Z1302,Z5013,Z1302,Z1302⟩,⟨(R Z2241 u111 111),(R Z5867 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3196,(R Z6978 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z499,Z4494,Z7726,Z499⟩,⟨Z1496,Z5155,Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R Z6174 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7109 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z691,(R Z4743 u72 72),Z691,Z691⟩,⟨Z1789,(R Z5529 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2732 113),(R Z6438 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,(R Z7218 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z936,(R Z4877 u72 72),Z936,Z936⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5662 u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),(R Z6619 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3859,(R (R Z7341 u83 83) u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R Z7423 u92 92),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4916,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5727 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6685,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4188,(R Z7661 u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨Z1345,(R Z5089 u87 87),Z1345,Z1345⟩,⟨(R u112 Z2287 112),Z6043,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3227,Z7000,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z555 79),Z4560,Z7759,(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),(R Z5438 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z7132,Z3489,Z3489⟩⟩,⟨⟨Z723,(R (R (R Z4802 u72 72) u87 87) u96 96),Z723,Z723⟩,⟨Z1826,Z5565,Z1826,Z1826⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6491 u92 92),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3694,(R Z7240 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4018 u72 72),(R Z7480 u116 116),(R u1 Z41 1)⟩,⟨Z1262,(R Z4968 u96 96),Z1262,Z1262⟩,⟨(R u42 Z2148 42),Z5766,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3100,Z6890,Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4378 u96 96),(R Z7683 u92 92),Z406⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨(R Z2347 u111 111),(R Z6090 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),(R Z7048 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u68 Z602 68),Z4676,Z7790,(R u68 Z602 68)⟩,⟨(R Z1628 u24 24),(R (R Z5462 u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6278 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,Z7161,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z751 79),(R Z4824 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z5597,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2921 49),Z6539,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3733,(R Z7260 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4080 u96 96),Z7586,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1290,(R Z4991 u96 96),Z1290,Z1290⟩,⟨Z2214,(R Z5829 u120 120),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R Z6921 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4440,Z7704,Z455⟩,⟨Z1469,Z5137,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R Z4724 u120 120),(R Z7837 u116 116),(R u79 Z658 79)⟩,⟨(R u102 Z1751 102),(R Z5502 u87 87),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2671 u20 20),(R Z6339 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3595,(R (R Z7186 u82 82) u83 83),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4849 u72 72) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1970 102),Z5630,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2978,Z6583,Z2978,Z2978⟩,⟨Z3797,(R Z7288 u82 82),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4140,(R (R Z7640 u92 92) u116 116),(R u65 Z221 65)⟩,⟨Z1306,Z5019,Z1306,Z1306⟩,⟨(R u42 Z2246 42),(R Z5891 u83 83),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3200,Z6982,Z3200,Z3200⟩⟩,⟨⟨(R Z508 u106 106),Z4510,Z7732,(R Z508 u106 106)⟩,⟨Z1501,(R Z5169 u120 120),Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R Z6191 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z7114 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z696,(R Z4749 u72 72),Z696,Z696⟩,⟨Z1799,(R Z5534 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z6445,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R Z7223 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z1023,(R (R Z4891 u72 72) u120 120),Z1023,Z1023⟩,⟨(R u40 Z2036 40),Z5671,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3016 u106 106),Z6654,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3864,(R Z7349 u83 83),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R (R Z7431 u92 92) u116 116),(R u65 Z23 65)⟩,⟨(R Z1151 u24 24),(R Z4952 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R Z5738 u96 96),Z2135,Z2135⟩,⟨Z3080,Z6695,Z3080,Z3080⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4326 u87 87) u96 96),(R Z7665 u92 92),(R u86 Z290 86)⟩,⟨Z1356,(R Z5094 u87 87),Z1356,Z1356⟩,⟨Z2301,Z6062,Z2301,Z2301⟩,⟨(R u63 Z3233 63),(R Z7028 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z565,(R Z4578 u120 120),(R Z7763 u116 116),Z565⟩,⟨(R u86 Z1544 86),(R (R Z5443 u87 87) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2542 49),(R Z6231 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,Z7136,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4808 u72 72) u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1835 40),Z5576,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2815 63),Z6503,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R Z7245 u82 82) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u72 72),(R Z7567 u92 92),(R u1 Z45 1)⟩,⟨Z1268,Z4974,Z1268,Z1268⟩,⟨(R u42 Z2152 42),Z5777,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3120 u92 92),Z6900,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z420 1),Z4402,(R Z7687 u92 92),(R u1 Z420 1)⟩,⟨Z1413,Z5115,Z1413,Z1413⟩,⟨Z2358,Z6098,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7052 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4688,Z7803,Z618⟩,⟨Z1659,(R Z5468 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R Z6290 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,Z7165,Z3559,Z3559⟩⟩,⟨⟨Z758,(R Z4830 u72 72),Z758,Z758⟩,⟨(R u102 Z1906 102),(R Z5603 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),Z6551,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3739,(R Z7267 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4098,Z7604,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1294,Z5001,Z1294,Z1294⟩,⟨Z2223,(R Z5836 u120 120),Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R Z6959 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4462,(R Z7709 u116 116),(R u42 Z475 42)⟩,⟨Z1478,(R Z5143 u96 96),Z1478,Z1478⟩,⟨(R u112 Z2493 112),Z6151,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3322,Z7098,Z3322,Z3322⟩⟩,⟨⟨Z671,Z4732,(R Z7843 u116 116),Z671⟩,⟨Z1770,Z5509,Z1770,Z1770⟩,⟨(R u49 Z2701 49),Z6406,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3614,(R Z7192 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5650 u120 120),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2987,Z6595,Z2987,Z2987⟩,⟨Z3811,(R Z7292 u82 82),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4150,(R Z7644 u92 92),(R u65 Z232 65)⟩,⟨Z1320,(R Z5033 u120 120),Z1320,Z1320⟩,⟨(R u42 Z2257 42),Z5915,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3208,Z6987,Z3208,Z3208⟩⟩,⟨⟨Z512,(R Z4524 u96 96),(R Z7738 u116 116),Z512⟩,⟨Z1507,(R Z5184 u120 120),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z6198 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,Z7118,Z3437,Z3437⟩⟩,⟨⟨Z704,(R Z4756 u72 72),Z704,Z704⟩,⟨Z1810,(R Z5540 u96 96),Z1810,Z1810⟩,⟨Z2753,(R Z6451 u92 92),Z2753,Z2753⟩,⟨Z3649,(R (R Z7227 u82 82) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R Z1046 u22 22),(R Z4896 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R Z5695 u120 120),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨(R u63 Z3025 63),(R Z6662 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3874,(R Z7357 u83 83),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R Z7387 u83 83),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4906 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2089 42),(R Z5709 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3049 127),Z6671,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,Z4168,(R Z7650 u92 92),Z244⟩,⟨(R (R Z1336 u82 82) u92 92),Z5046,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u112 Z2274 112),Z5947,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3216,Z6992,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4542 u96 96) u120 120),Z7744,(R u15 Z531 15)⟩,⟨Z1519,(R (R Z5420 u87 87) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2529 113),(R Z6211 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7124,Z3458,Z3458⟩⟩,⟨⟨Z715,(R Z4763 u72 72),Z715,Z715⟩,⟨Z1817,(R Z5548 u120 120),Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6471 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3666,(R (R Z7233 u82 82) u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3990 u72 72) u87 87),Z7448,(R u65 Z28 65)⟩,⟨Z1241,(R Z4958 u87 87),Z1241,Z1241⟩,⟨(R u42 Z2141 42),(R Z5746 u96 96),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3091,(R Z6706 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z309 15),(R Z4350 u87 87),(R Z7676 u92 92),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R Z5101 u87 87),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2328,Z6071,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R (R Z7037 u82 82) u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z587 u4 4),Z4628,Z7770,(R Z587 u4 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5452 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6251 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,Z7146,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),(R Z4814 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5585 u120 120),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2860,(R Z6522 u116 116),Z2860,Z2860⟩,⟨Z3710,(R Z7251 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4048 u72 72),(R Z7576 u92 92),(R u65 Z68 65)⟩,⟨Z1282,(R Z4980 u96 96),Z1282,Z1282⟩,⟨(R u42 Z2159 42),(R Z5786 u120 120),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3127 63),(R Z6906 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4419,(R Z7694 u116 116),(R u65 Z440 65)⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u112 Z2378 112),Z6118,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3268 63),(R Z7063 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4699 u120 120),Z7814,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5487 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6310,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z764 15),(R Z4837 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),Z5611,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2953 113),(R Z6559 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3763,(R (R Z7280 u82 82) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,Z4114,Z7632,Z194⟩,⟨Z1299,(R (R Z5009 u96 96) u120 120),Z1299,Z1299⟩,⟨(R Z2237 u111 111),(R Z5860 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3192,(R Z6974 u92 92),Z3192,Z3192⟩⟩,⟨⟨Z491,Z4476,Z7722,Z491⟩,⟨Z1493,Z5151,Z1493,Z1493⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6166,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3328,Z7106,Z3328,Z3328⟩⟩,⟨⟨Z688,(R Z4739 u72 72),(R Z7850 u116 116),Z688⟩,⟨Z1786,Z5520,Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R (R Z7215 u82 82) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4865 u72 72) u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2016,(R Z5658 u96 96),Z2016,Z2016⟩,⟨Z3004,Z6611,Z3004,Z3004⟩,⟨Z3847,(R (R Z7338 u83 83) u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R Z7411 u92 92),(R u1 Z12 1)⟩,⟨(R u86 Z1112 86),(R Z4910 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2121,(R Z5715 u96 96),Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z6679 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4182,(R (R Z7657 u92 92) u116 116),(R Z268 u22 22)⟩,⟨Z1341,(R Z5055 u120 120),Z1341,Z1341⟩,⟨Z2278,(R Z6035 u82 82),Z2278,Z2278⟩,⟨Z3224,Z6997,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z545 79),(R Z4550 u96 96),(R Z7756 u116 116),(R u79 Z545 79)⟩,⟨(R u86 Z1531 86),(R (R Z5432 u87 87) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2533 113),(R Z6219 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7128,Z3465,Z3465⟩⟩,⟨⟨Z720,(R (R Z4799 u72 72) u87 87),Z720,Z720⟩,⟨Z1821,Z5561,Z1821,Z1821⟩,⟨(R u102 Z2787 102),(R (R Z6483 u92 92) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3690,(R (R Z7237 u82 82) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u72 72) u96 96),(R Z7465 u116 116),(R u65 Z34 65)⟩,⟨Z1257,(R Z4964 u87 87),Z1257,Z1257⟩,⟨(R u42 Z2145 42),Z5762,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3095,(R Z6884 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4368 u87 87),(R Z7680 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1398,Z5105,Z1398,Z1398⟩,⟨(R Z2343 u111 111),Z6083,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3250 127),(R Z7043 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u4 4),Z4646,Z7786,(R Z591 u4 4)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5458 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6262 u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z7158,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z747 79),(R Z4820 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z5593,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2871 40),Z6534,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3722,(R Z7255 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,Z7583,(R u1 Z104 1)⟩,⟨Z1287,(R Z4988 u120 120),Z1287,Z1287⟩,⟨Z2209,(R Z5825 u120 120),Z2209,Z2209⟩,⟨(R u127 Z3151 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4428 u96 96),Z7700,(R u65 Z449 65)⟩,⟨Z1464,Z5130,Z1464,Z1464⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6130,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3291 127),Z7072,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R Z7834 u116 116),(R u79 Z648 79)⟩,⟨Z1712,(R Z5498 u87 87),Z1712,Z1712⟩,⟨Z2668,Z6330,Z2668,Z2668⟩,⟨Z3591,(R (R Z7178 u82 82) u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R Z4846 u72 72) u120 120),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u102 Z1967 102),Z5616,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2965,Z6567,Z2965,Z2965⟩,⟨Z3793,(R Z7285 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4134,(R Z7637 u92 92),(R u1 Z201 1)⟩,⟨Z1303,Z5015,Z1303,Z1303⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨Z3197,(R (R Z6979 u92 92) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z502,Z4496,(R Z7727 u116 116),Z502⟩,⟨Z1497,Z5156,Z1497,Z1497⟩,⟨(R u49 Z2511 49),(R Z6182 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z7110 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z692,(R Z4745 u72 72),Z692,Z692⟩,⟨Z1791,Z5530,Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z6439 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,(R Z7219 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R Z939 u20 20),(R Z4881 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5667,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3013,Z6623,Z3013,Z3013⟩,⟨Z3860,(R Z7343 u83 83),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3903,(R Z7424 u92 92),(R u65 Z20 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4918 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2131 u106 106),(R (R Z5729 u96 96) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,Z6686,Z3068,Z3068⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4314 u87 87),(R Z7662 u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨Z1349,(R Z5090 u87 87),Z1349,Z1349⟩,⟨(R Z2292 u106 106),Z6050,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3228,Z7007,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z556 79),Z4568,(R Z7760 u116 116),(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),(R (R Z5440 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),(R Z6226 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z7133,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4803 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1829 40),Z5572,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6494,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3696,(R Z7242 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u72 72),(R Z7486 u116 116),(R u1 Z42 1)⟩,⟨Z1264,Z4969,Z1264,Z1264⟩,⟨(R u42 Z2149 42),Z5767,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3109,Z6891,Z3109,Z3109⟩⟩,⟨⟨(R u1 Z408 1),Z4384,(R Z7684 u92 92),(R u1 Z408 1)⟩,⟨Z1406,(R Z5112 u120 120),Z1406,Z1406⟩,⟨Z2348,(R Z6091 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z7049 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u68 Z606 68),(R Z4682 u120 120),Z7793,(R u68 Z606 68)⟩,⟨Z1629,(R (R Z5463 u87 87) u96 96),Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6282 u83 83) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3553,Z7162,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z752 79),(R Z4825 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),(R Z5598 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2927 49),Z6546,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3735,(R (R Z7262 u82 82) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,Z7587,(R u65 Z127 65)⟩,⟨Z1291,Z4992,Z1291,Z1291⟩,⟨Z2217,Z5830,Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R Z6934 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4446,Z7706,Z459⟩,⟨Z1470,(R Z5138 u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6146,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7095 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4726 u120 120),Z7839,(R u79 Z659 79)⟩,⟨(R u102 Z1757 102),(R (R Z5506 u87 87) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2672 u20 20),Z6346,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3596,(R Z7189 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4851 u72 72) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5638,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u42 Z2981 42),Z6587,(R u42 Z2981 42),(R u42 Z2981 42)⟩,⟨Z3799,(R Z7289 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4142,(R Z7641 u92 92),(R u65 Z225 65)⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨Z2250,Z5903,Z2250,Z2250⟩,⟨Z3201,Z6983,Z3201,Z3201⟩⟩,⟨⟨(R Z509 u106 106),Z4512,Z7735,(R Z509 u106 106)⟩,⟨Z1503,Z5170,Z1503,Z1503⟩,⟨(R u49 Z2519 49),(R Z6193 u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3432,(R (R Z7115 u92 92) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z697,(R Z4750 u72 72),Z697,Z697⟩,⟨Z1800,(R Z5536 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z6446,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R (R Z7224 u82 82) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z1037,(R Z4892 u72 72),Z1037,Z1037⟩,⟨(R u40 Z2037 40),(R Z5684 u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3017 u106 106),Z6655,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3866,(R (R Z7350 u83 83) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3963 u120 120),(R Z7432 u92 92),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z4953 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2137 42),(R (R Z5740 u96 96) u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3085,Z6698,Z3085,Z3085⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4328 u87 87) u96 96),(R Z7666 u92 92),(R u102 Z291 102)⟩,⟨Z1361,(R Z5096 u87 87),Z1361,Z1361⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z7030,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z568,Z4584,Z7765,Z568⟩,⟨(R u86 Z1546 86),(R Z5444 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),(R Z6234 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1846,(R Z5578 u120 120),Z1846,Z1846⟩,⟨(R u63 Z2826 63),Z6510,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7246 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4038 u72 72) u120 120),(R Z7568 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1271,(R Z4976 u120 120),Z1271,Z1271⟩,⟨(R u42 Z2153 42),Z5778,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6901 u82 82) u83 83),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4404,Z7688,(R u1 Z424 1)⟩,⟨(R Z1415 u20 20),(R Z5116 u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u42 Z2367 42),Z6099,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7056 u83 83) u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4690,Z7804,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5471 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6291 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3561,Z7166,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),(R Z4832 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R (R Z5605 u96 96) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6554,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3741,(R (R Z7269 u82 82) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4100,Z7611,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1295,(R Z5002 u96 96),Z1295,Z1295⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨(R u127 Z3166 127),Z6970,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4466,Z7711,(R u42 Z478 42)⟩,⟨Z1480,(R (R Z5145 u96 96) u120 120),Z1480,Z1480⟩,⟨(R u112 Z2496 112),Z6155,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨Z679,(R Z4733 u72 72),Z7845,Z679⟩,⟨Z1771,(R Z5510 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2705 49),Z6407,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,(R Z7197 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z4857 u72 72) u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5651 u120 120),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2992,Z6598,Z2992,Z2992⟩,⟨Z3813,(R Z7321 u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4152,(R Z7646 u92 92),(R u65 Z233 65)⟩,⟨Z1321,Z5034,Z1321,Z1321⟩,⟨(R u42 Z2258 42),Z5931,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3209,Z6988,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),(R Z4530 u96 96),Z7739,(R u15 Z518 15)⟩,⟨Z1510,(R Z5190 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6199 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,Z7119,Z3439,Z3439⟩⟩,⟨⟨Z708,(R (R Z4757 u72 72) u96 96),Z708,Z708⟩,⟨Z1812,(R Z5541 u96 96),Z1812,Z1812⟩,⟨Z2755,(R Z6454 u92 92),Z2755,Z2755⟩,⟨Z3651,(R (R Z7228 u82 82) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4897 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z5699 u120 120),Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z6663 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3875,(R (R Z7359 u83 83) u116 116),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34152 ok34152)
