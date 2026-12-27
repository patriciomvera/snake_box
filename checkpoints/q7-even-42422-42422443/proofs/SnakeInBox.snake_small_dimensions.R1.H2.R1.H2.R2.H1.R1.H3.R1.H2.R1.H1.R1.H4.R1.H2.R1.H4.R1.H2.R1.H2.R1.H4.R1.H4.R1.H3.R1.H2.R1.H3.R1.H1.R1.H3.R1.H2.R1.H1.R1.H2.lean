import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 972878681830260792) (lf 57349)) (node (lf 11142328850567594852390) (lf 138550545711156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 927853686846767176) (lf 62127843385361) (lf 62127843385361)) (node (lf 111830139851395719213236274) (lf 97865662087176) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 900799099506311300) (lf 1335380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669479) (lf 810733698323644444) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1135024762163822678) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 891803990382395404) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 109960827043856) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 100061195714600) (lf 1663171) (lf 1663171)) (node (lf 138553297830044) (lf 945860935041040404) (lf 138553297830044) (lf 138553297830044)) (node (lf 3227907) (lf 101166210285606) (lf 3227907) (lf 3227907))) (node (node (lf 270359) (lf 1080976070419546128) (lf 270359) (lf 270359)) (node (lf 119310502125765) (lf 8855337974269622157364) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731139051561) (lf 105015709368376) (lf 57731139051561) (lf 57731139051561)) (node (lf 3547567) (lf 13556875338) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3539313) (lf 945863681135755332) (lf 1204359)) (node (lf 131954281660560) (lf 117660227125306) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026183699) (lf 963880277863219272) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724904574675183108148) (lf 828737103596027912) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887580933094851559428) (lf 13691543592) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953526455) (lf 810733701276532764) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054346960968) (lf 12818907144) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 68727329366109) (lf 111060607123476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966516703378) (lf 8855139796094808195088) (lf 98966516703378) (lf 98966516703378)) (node (lf 1026932878448541828) (lf 1080973869248479272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942181) (lf 12819251250) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 655402) (lf 3260685) (lf 3260685))) (node (node (lf 1237135) (lf 1134986279256850448) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 9298140896832749518900) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 122608834707526) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 134154915053656) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 8117540278809540624454) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 119860189937736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 1080981572004216918) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023639) (lf 972852292208951304) (lf 2023639) (lf 2023639))) (node (node (lf 13892706443) (lf 105564055797824) (lf 13892706443) (lf 13892706443)) (node (lf 1532061) (lf 112160655704092) (lf 1532061) (lf 1532061)) (node (lf 138003542139035) (lf 1099000913752653832) (lf 138003542139035) (lf 138003542139035)) (node (lf 974959) (lf 7969822183543728963604) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 7600869285471334072336) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 1135026961187029032) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 778320) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 11946262578) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 12080021544) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 7600959380553625829434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 1099000918181838922) (lf 7449960527) (lf 7449960527)) (node (lf 3277139) (lf 972878680487821354) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 89619862126608) (lf 9002984000946279481426) (lf 13355901063)) (node (lf 16443154611) (lf 138552290541646) (lf 16443154611) (lf 16443154611)) (node (lf 64327135043605) (lf 9298140911126400680014) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443580633) (lf 990873288056143884) (lf 16443580633) (lf 16443580633))) (node (node (lf 87970662170760) (lf 119857706909780) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564855) (lf 9298140883638609985564) (lf 1564855) (lf 1564855)) (node (lf 68725718605853) (lf 122610042732556) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 7969939277134040809492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 7600923328666862616592) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745223) (lf 963865984212058158) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1826924) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 118760409858116) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583015338118) (lf 109962840309806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 112163071721536) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 1044953867785855064) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244381) (lf 7969885253729721565240) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548869) (lf 3309929) (lf 9003002001051137835064) (lf 548869)) (node (lf 16040452263) (lf 13691699254) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540187664) (lf 1080976074177642568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443662515) (lf 111059801817096) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576452) (lf 16107462768) (lf 109960827576452) (lf 109960827576452)) (node (lf 7010591510958326464662) (lf 927827290380107804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1135039055815114848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 972878680487821324) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509587) (lf 117657408552976) (lf 46731190509587) (lf 46731190509587)) (node (lf 11953868501719538221060) (lf 927843783054671912) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 778327) (lf 1004421474092253204) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 11140726822) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 927820694518611984) (lf 221199) (lf 221199)) (node (lf 119310502125705) (lf 112162266415156) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282128667113555558440) (lf 909834883244310596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 14764703824) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3277173) (lf 972885278900027460) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 13691781184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222074355730) (lf 1135017065582428232) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662517) (lf 8560117987306438590472) (lf 16443662517) (lf 16443662517))) (node (node (lf 1206980094371930116) (lf 131952334995496) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 32439015923739) (lf 7600923335263932383260) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 882780300131205128) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 120956211920916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 112159850037264) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 131955086458920) (lf 56630687948871) (lf 56630687948871)) (node (lf 876579) (lf 12348809272) (lf 876579) (lf 876579)) (node (lf 3408145) (lf 15570108458) (lf 3408145) (lf 3408145))) (node (node (lf 1826959) (lf 100066027552796) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 7379535399074901999670) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 990900776048754758) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440975) (lf 15570141288) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 3506559) (lf 990902974870585418) (lf 1105927)) (node (lf 31339638579221) (lf 13826097230) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 131955086458976) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 7969939270536971042824) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 112163609141320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581213) (lf 1135019266753396764) (lf 1581213) (lf 1581213)) (node (lf 138003407790235) (lf 778252) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 882786896194338836) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 8855247882485865283600) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 819750795330633774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 14966997074) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 111063023042616) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 13422362664) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 963872581281824826) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 14966161488) (lf 16175194343) (lf 16175194343)) (node (lf 3408215) (lf 990910671452045354) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541129293831) (lf 1335336) (lf 9003002018643323879512) (lf 22541129293831)) (node (lf 134702591025301) (lf 16107044948) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254355) (lf 981902372551442516) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248886969) (lf 12348489740) (lf 17248886969) (lf 17248886969))) (node (node (lf 5570207763) (lf 117658683703382) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705568800) (lf 810743593928343592) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718556701) (lf 12819005460) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 9002956945263654748180) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875817996) (lf 864770299735310352) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729796874309) (lf 7379562419573154644020) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863)) (node (lf 3309881) (lf 134153572876356) (lf 3309881) (lf 3309881))) (node (node (lf 57728185999399) (lf 11677728814) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 8855365002464456196160) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242064) (lf 120953527591004) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3408225) (lf 909828287046959160) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3260781) (lf 8560181070686570725444) (lf 286739)) (node (lf 1581231) (lf 12214599734) (lf 1581231) (lf 1581231)) (node (lf 63227757764691) (lf 927851480844189768) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 120955406614536) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 864780749122306076) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 1134992876326158364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 115461539487826) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 1098993765584617484) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156114) (lf 138548129792016) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 125907840344261) (lf 927847081589604392) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 122605479493652) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 79171280338960) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 8855364995867386429492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 972885278027612228) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 118761349382226) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 9003056050843736145988) (lf 7158066364012550996100)) (node (lf 133602945179827) (lf 119859653066816) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954113218) (lf 1080977173957705806) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443547829) (lf 7969876220142187741192) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154255887) (lf 98966986031156) (lf 3154255887) (lf 3154255887)) (node (lf 16845856947) (lf 8855301932278463594524) (lf 16845856947) (lf 16845856947)) (node (lf 104575551798932480008470554) (lf 122604673957896) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050869) (lf 7231871355800711905300) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642899) (lf 1080943082922639376) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 113256140750888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 14966882372) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 107764085456946) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 113260167282716) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 112162400534582) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441600868458) (lf 122608834936902) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 828753596270444582) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 702640711203520528) (lf 990910671452045392) (lf 4765048839)) (node (lf 1387139475112869908) (lf 1671264) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 64327672078421) (lf 981897974504915022) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896665) (lf 8117540244724680163336) (lf 16577896665) (lf 16577896665))) (node (node (lf 44531361882121) (lf 13690896419) (lf 44531361882121) (lf 44531361882121)) (node (lf 2072733) (lf 963856087936303132) (lf 2072733) (lf 2072733)) (node (lf 9224371956933029609626) (lf 122608700391436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 8560172037099036901396) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 819734303461523472) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 8855301942174068244526) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 14765514844) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 120958627840056) (lf 3309867) (lf 3309867))) (node (node (lf 56628540153895) (lf 14362001448) (lf 56628540153895) (lf 56628540153895)) (node (lf 14765629636) (lf 900825484228100160) (lf 14765629636) (lf 14765629636)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 7305793459875714990136) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205138888510980100) (lf 12215148598) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796967) (lf 131955757547606) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 119853210615892) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913526968) (lf 655372) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10134659219) (lf 1135026961187029059) (lf 10134659219) (lf 10134659219)) (node (lf 2105537) (lf 95663954444328) (lf 2105537) (lf 2105537)) (node (lf 139103053766861) (lf 1004400583371014164) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105597) (lf 8560280123490093989908) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230805) (lf 7600959357463881646096) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 7896071253637961613364) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 120959567364166) (lf 3522875) (lf 3522875))) (node (node (lf 1333122668064743462) (lf 105565196386356) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 53331750412361) (lf 1080969471202066496) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952553) (lf 828737101985054728) (lf 17248952553) (lf 17248952553)) (node (lf 3514795) (lf 1044936275599687736) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 107759387934788) (lf 1204357)) (node (lf 16174669969) (lf 109963645616186) (lf 16174669969) (lf 16174669969)) (node (lf 63227623530515) (lf 981894675970031688) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727329415253) (lf 6789149491433807593480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 111061010333835) (lf 981874339434151964) (lf 111061010333835) (lf 111061010333835)) (node (lf 35737953558569) (lf 7379508363183486566428) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 74773166129160) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298289549712696230074) (lf 97866467393556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626131) (lf 7379400270195359711248) (lf 99516339626131) (lf 99516339626131)) (node (lf 1026932878649893058) (lf 112163608395816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106390194929471084095537184) (lf 14966636582) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326217) (lf 12348489770) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 981863890047156240) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 1080962874132299828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 1044942872669577284) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424585) (lf 134154512400466) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 990900775847329862) (lf 4630585349)) (node (lf 133603213631667) (lf 13691846728) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 131955086458964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 7969885227341442498568) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956871) (lf 105558753935395) (lf 9731956871) (lf 9731956871)) (node (lf 12953542837) (lf 900805693018800156) (lf 12953542837) (lf 12953542837)) (node (lf 138003542139091) (lf 990866691188293640) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 1044916484390076436) (lf 1056891) (lf 1056891))) (node (node (lf 963870385950048390) (lf 918829991159250960) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393167559) (lf 131948912214056) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 13556768842) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 115460666966066) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 10469769244) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 963870382258569270) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 1004423676739420234) (lf 7584211051) (lf 7584211051)) (node (lf 3293521) (lf 990883183661285414) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 127550597431376) (lf 13355786375)) (node (lf 12416622771) (lf 117661569302606) (lf 12416622771) (lf 12416622771)) (node (lf 64327403610133) (lf 963883576398102606) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577667257) (lf 9003001974662858768392) (lf 16577667257) (lf 16577667257))) (node (node (lf 10035389081661512728584) (lf 113260637093966) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 516151) (lf 1134992876326518812) (lf 516151) (lf 516151)) (node (lf 68725987057755) (lf 14965932044) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023647) (lf 972858889278717972) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 7379535378184181071888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 9298086850338686091310) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 15570108511) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 108864805060676) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120685952352403462) (lf 16912449576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435743043599) (lf 9298059838636526469184) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 122609640243282) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440987) (lf 8117450199120411656248) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205152083120300036) (lf 13423108168) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101717107957927) (lf 16107044960) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 138546787385428) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153055660596461752) (lf 15570108428) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12013723795) (lf 9664004112) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 927840484519739432) (lf 614467) (lf 614467)) (node (lf 121510666272924) (lf 891794096455729172) (lf 121510666272924) (lf 121510666272924)) (node (lf 3162371) (lf 9003056024455457079316) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 9298059812248247402512) (lf 14832378013) (lf 14832378013)) (node (lf 57730333745161) (lf 9298023803242437673012) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1044932977064927282) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 13556645962) (lf 3440961) (lf 3440961))) (node (node (lf 10994736874783047434250) (lf 12080283700) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 9298140903429819285568) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 7748299118475156291592) (lf 7852679219) (lf 7852679219)) (node (lf 3228003) (lf 945857084065988664) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 9002983986652628320312) (lf 90117)) (node (lf 11142328850567594852366) (lf 102266795671606) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 112163608494152) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 101164197019656) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 14362632278) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617327796375) (lf 864776894657396764) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 1080983764853325914) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332411) (lf 882806686598234124) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 13691387920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 100062001020968) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 945837291984273428) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 927820693713305616) (lf 270351) (lf 270351)) (node (lf 128106595147973) (lf 9298059832039456702516) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1098983324787834936) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178821) (lf 134153975529546) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3539315) (lf 9002956971651933814852) (lf 1335431)) (node (lf 1466419) (lf 12483035194) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 981894676372734024) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 7748461248061741924360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1206973497100812292) (lf 113260637044776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 14564384969) (lf 9127583752) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419804) (lf 9932767252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 98966046916740) (lf 810727101253877776) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630279) (lf 113263388508200) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 11946156082) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 14093533226) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 9298239956233342550032) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 1080962874132398132) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1004418178912763974) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 127558113624156) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 8929061900174174208146) (lf 13422559304) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 119860458422362) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023607) (lf 990866690986868744) (lf 2023607) (lf 2023607))) (node (node (lf 11745222791) (lf 1080969474624847936) (lf 11745222791) (lf 11745222791)) (node (lf 2072763) (lf 981896879422521372) (lf 2072763) (lf 2072763)) (node (lf 138003407855819) (lf 81370235961356) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8117396136133673811988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 810727103401459728) (lf 6107127827) (lf 6107127827)) (node (lf 127008023109831) (lf 131948912312360) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 1826896) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 134152364916786) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 12214255656) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 900822186498523194) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449927727) (lf 122609640030288) (lf 7449927727) (lf 7449927727)) (node (lf 3293523) (lf 101162317971498) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 9003002015344788996178) (lf 13356032135)) (node (lf 134702322573461) (lf 14362001492) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 1080977167783559246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443580601) (lf 11140382732) (lf 16443580601) (lf 16443580601))) (node (node (lf 1204243) (lf 10939531348) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 1080949679992864796) (lf 1564847) (lf 1564847)) (node (lf 68725987057749) (lf 120952655151116) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 8117513229723985657876) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521677) (lf 864770298930003984) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964745) (lf 819754093865517108) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 16376127604) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 120959433146436) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981061849222) (lf 13691633710) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 1080976073640771648) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 118754504335448) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277149) (lf 8560181064089500958776) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 90119) (lf 3178861) (lf 1044936275868319800) (lf 90119)) (node (lf 16040452239) (lf 113261912113206) (lf 16040452239) (lf 16040452239)) (node (lf 12396716473473078771728) (lf 1135019269706186824) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880275) (lf 9127460872) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 85767544438812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1826879) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 1044936275599491084) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 119856431841296) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940559313576148996) (lf 102261024309288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 778319) (lf 990873288258060308) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 115459861659686) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 8855364976076177129488) (lf 188431) (lf 188431)) (node (lf 128106595147913) (lf 1135019268364009524) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 1004413780731969604) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3293509) (lf 15570108496) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3309941) (lf 9002983993249698086980) (lf 1597579)) (node (lf 92487031319406406267060242) (lf 113262583201856) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361377491) (lf 113263388557390) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 828737105475076104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 864790088797028387) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909018) (lf 864776895999770652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 67626206978123) (lf 1004410478170505224) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599029) (lf 127553281785876) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838659603) (lf 927820693310341136) (lf 5838659603) (lf 5838659603)) (node (lf 47834057990151) (lf 138552156323880) (lf 47834057990151) (lf 47834057990151)) (node (lf 942115) (lf 14966784056) (lf 942115) (lf 942115)) (node (lf 3457297) (lf 884778) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 7379562420672666271798) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 1004423676470984774) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 134155988795496) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 8117540281008563880010) (lf 1543577607)) (node (lf 64325255864371) (lf 1671252) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 138552156323936) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 109956800512035) (lf 1187857) (lf 1187857)) (node (lf 2072769) (lf 927827290783072284) (lf 2072769) (lf 2072769)) (node (lf 9224371956933029675210) (lf 1826828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 7748515297854340235284) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 9297969740255699828752) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 7379535394676855488558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 14497079384) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 12348686392) (lf 3457321) (lf 3457321))) (node (node (lf 30239724216359) (lf 1671208) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758972100) (lf 981886979791339578) (lf 13758972100) (lf 13758972100)) (node (lf 16175194319) (lf 134155384815696) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 1044956066809085994) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133315338247) (lf 11678277678) (lf 1098997064119713880) (lf 40133315338247)) (node (lf 16443154581) (lf 16912449620) (lf 16443154581) (lf 16443154581)) (node (lf 48934106587159) (lf 117654187327572) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248755897) (lf 13153894412) (lf 17248755897) (lf 17248755897))) (node (node (lf 5570224147) (lf 117660831187030) (lf 5570224147) (lf 5570224147)) (node (lf 1441222253865320480) (lf 864786790262095912) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12839492374438441861204) (lf 9932890132) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657969249) (lf 8117540251321749930004) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164980977407000588) (lf 8855301925681393827856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 918839889179967540) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 111063962566726) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241161) (lf 131953073193006) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 963875879145603136) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323209296) (lf 122610311331932) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3440993) (lf 945857082321141816) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 945863679390908484) (lf 77978150488493595035746308)) (node (lf 1433745) (lf 131953610063926) (lf 1433745) (lf 1433745)) (node (lf 47834460741651) (lf 8855365006862502707272) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 127552476479496) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 864776894858919964) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 6641611578635998052380) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 118760074371160) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250203) (lf 1098999263142838284) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645083369476) (lf 702640709391581200) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 112713432342661) (lf 105558753935400) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332555800657) (lf 1099000914557960212) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 11140956198) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 1080943082922999824) (lf 1319055) (lf 1319055)) (node (lf 128107668906121) (lf 9298086853637220974644) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 1004421477313478724) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227975) (lf 120960372670546) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3187075) (lf 909835981749305414) (lf 1089541)) (node (lf 133603213615283) (lf 12885688384) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 117661435084884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 8560172030501967134728) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301739535) (lf 100066497560630) (lf 5301739535) (lf 5301739535)) (node (lf 16845856923) (lf 9298023790048298139676) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961242) (lf 945830694914506760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050845) (lf 7969741118750436147220) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159239) (lf 1134986279256391696) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 1080977167783411752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 13289119814) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 108863597101106) (lf 3195157) (lf 3195157))) (node (node (lf 6509830173) (lf 10469670940) (lf 6509830173) (lf 6509830173)) (node (lf 129207314784459) (lf 927841584434233398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441399517284) (lf 1099000917913403462) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 8117396146029278461990) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 89619861667856) (lf 1044953867785797712) (lf 9597689991)) (node (lf 11363716797751741530132) (lf 16107798640) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133264076821) (lf 113256140800078) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896633) (lf 8560262102494514708488) (lf 16577896633) (lf 16577896633))) (node (node (lf 44532435656717) (lf 119860458373155) (lf 44532435656717) (lf 44532435656717)) (node (lf 1135012671697354908) (lf 981870486714220572) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9224371956382669815962) (lf 108858027065356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 882786898073387028) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 8855256889685120040976) (lf 12550627467) (lf 12550627467)) (node (lf 44535120453701) (lf 900815589428756526) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 14764728412) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 127555697705016) (lf 3326251) (lf 3326251))) (node (node (lf 56628540137479) (lf 14630469672) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 8043681241621995257920) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1004423677276291154) (lf 16040911055) (lf 16040911055)) (node (lf 3293529) (lf 882806687403638840) (lf 3293529) (lf 3293529)))) (node (node (node (lf 79791760605864921497911300) (lf 12483584058) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633258007) (lf 138552827412566) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 1080983764853276756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913395896) (lf 14093533196) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403094675) (lf 131952334995552) (lf 10403094675) (lf 10403094675)) (node (lf 12953526433) (lf 819754091852234792) (lf 12953526433) (lf 12953526433)) (node (lf 121510733389981) (lf 1004403881905946644) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050865) (lf 990873289130475540) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 8043681215233716191248) (lf 14832345243) (lf 14832345243)) (node (lf 57730333810761) (lf 8043645206227906461748) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 122607492530226) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935))) (node (node (lf 10920940896786378440712) (lf 109963242962996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843434569) (lf 1135012667535818816) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541480) (lf 972852292208394248) (lf 140753663541480) (lf 140753663541480)) (node (lf 3539297) (lf 101162318168120) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1098986069003206724) (lf 1335429)) (node (lf 1581201) (lf 13691732026) (lf 1581201) (lf 1581201)) (node (lf 63228026216531) (lf 109957605916744) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329169461) (lf 828737101985300488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944059559947) (lf 89620667432988) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737953542185) (lf 7600869292068403839004) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438565960) (lf 122604673400840) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626117) (lf 702640712344371216) (lf 99516339626117) (lf 99516339626117)) (node (lf 918844288368394372) (lf 927851479636181032) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106390194929471084095471648) (lf 1564714) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 13153894442) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 8855419019271705673744) (lf 1269903) (lf 1269903)) (node (lf 1044953874296258696) (lf 1135006070466052148) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 107759388057668) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 120960775323736) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1044943972181082182) (lf 1409392645)) (node (lf 133602945163411) (lf 113263120072776) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076883) (lf 138552156323924) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 8117459179931387346952) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 105564055699520) (lf 11745239183) (lf 11745239183)) (node (lf 1581243) (lf 900805693824106524) (lf 1581243) (lf 1581243)) (node (lf 121510733439131) (lf 1044909887320743944) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 801722102901522452) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 6862999522521609830416) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 138546787287080) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 14966931530) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 118759201898546) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 131951865233436) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 918839889582620730) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 1044946171204460618) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 8117540261217354580006) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 864770297789153296) (lf 134148204101712) (lf 11208351879)) (node (lf 101716973740181) (lf 119860592590926) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045637) (lf 8855401038958056620110) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248985321) (lf 1044909887589253128) (lf 17248985321) (lf 17248985321))) (node (node (lf 10035389081661512712200) (lf 113260637192270) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 516143) (lf 963856088607408156) (lf 516143) (lf 516143)) (node (lf 53332555816989) (lf 115455096930316) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 990873288056635412) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 837748701165731856) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 963865983540953134) (lf 48933703852103) (lf 48933703852103)) (node (lf 134155989721284) (lf 15571083368) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162419) (lf 111063828348996) (lf 3162419) (lf 3162419))) (node (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 927853686309896256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 1099000918718709842) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 8560172056890246201400) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110510650499207) (lf 1671331) (lf 110510650499207) (lf 110510650499207)) (node (lf 101717107957911) (lf 16912449632) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1135039055815114836) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 884748) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 98961684070440) (lf 680003) (lf 680003)) (node (lf 138553297944732) (lf 1004411578487455764) (lf 138553297944732) (lf 138553297944732)) (node (lf 3187075) (lf 1098959680724369428) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 927853683088670736) (lf 14832345237) (lf 14832345237)) (node (lf 99135164195684672269221896) (lf 7600959377255090946100) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454243913) (lf 122607492759602) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 115462277578826) (lf 3473729) (lf 3473729))) (node (node (lf 10994736881380117200906) (lf 117659824472116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 1080969471202164800) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896979) (lf 8117233999950018412552) (lf 7986896979) (lf 7986896979)) (node (lf 3260771) (lf 9002956965054864048184) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 8560280143281303289912) (lf 155653)) (node (lf 11142328850567594819598) (lf 105565330604086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078771784) (lf 981896882375311432) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960357789828) (lf 14362894422) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418983) (lf 900805692213231644) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 1135026961187078234) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255135803) (lf 101160438923276) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 864793387331960872) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1004418175557320724) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 7896134284241535614992) (lf 778273) (lf 778273)) (node (lf 110514274869385) (lf 112162266316852) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 891820484734795844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195205) (lf 14093533264) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3178869) (lf 8117540277710028996676) (lf 1597575)) (node (lf 32439284441139) (lf 131953878499386) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 9298140907827865796680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101521842143284) (lf 7969822176946659196936) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1206980094371930122) (lf 10939433000) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 105565532897460) (lf 7084387479601361141788) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564376776) (lf 14966390792) (lf 14564376776) (lf 14564376776)) (node (lf 14020102025499227619420) (lf 115458653700116) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 810733704834072708) (lf 864770297587630096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 47834058006599) (lf 13690896424) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 14966734898) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 14496235562) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 10469310492) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 1135006070466150452) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 972886377539240006) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 14764834908) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 972886378411655238) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 131954818023496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 1080983771027472474) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 1044909887320621064) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1135012670153392192) (lf 13892706439) (lf 13892706439)) (node (lf 1581237) (lf 112160655802396) (lf 1581237) (lf 1581237)) (node (lf 120410684874907) (lf 122605478772748) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8560117993903508357140) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 8043591143241168617488) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 138546787385384) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 14094426194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 107764488110136) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 12482723880) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 927843783457488954) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 122610042732624) (lf 7449731119) (lf 7449731119)) (node (lf 3342675) (lf 1098979471933243434) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 1134996725959720976) (lf 9003056058540317540434) (lf 7305658333200028598407)) (node (lf 12416622741) (lf 14630469716) (lf 12416622741) (lf 12416622741)) (node (lf 1761367) (lf 1135020364117311566) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 344076) (lf 16443449529) (lf 16443449529))) (node (node (lf 1543675923) (lf 13087014996) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047669792) (lf 1134992876326617116) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 53332555767837) (lf 7248535564) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 8560235087493820203028) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 7896071233846752313360) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 7084387492795500675124) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 16375513183) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 127556503011396) (lf 3506487) (lf 3506487))) (node (node (lf 8486322024707295297670) (lf 11677630510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 927847081992372288) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242088) (lf 122610042896472) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3318163) (lf 891813888537444408) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3195245) (lf 891820483728162884) (lf 155655)) (node (lf 131403384938639) (lf 12214501430) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 927851480038883400) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 115457848393736) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 89620666974236) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925142) (lf 981870486713860124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 107764958093380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 107757508788236) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 9664462864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97926681115941660810297348) (lf 900825483422728232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827035) (lf 1004423673115541524) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 9298086833846011674640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128107668906181) (lf 927840484922605620) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 945863680263340100) (lf 16175145191) (lf 16175145191)) (node (lf 3342661) (lf 884816) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3342709) (lf 8560280149878373056580) (lf 1335443)) (node (lf 102816619602099) (lf 12885590080) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 981897982155374670) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 7305793433487435923464) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973579) (lf 864790095440904244) (lf 1140973579) (lf 1140973579)) (node (lf 11585104751532957843482) (lf 8043645193033766928412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398212635) (lf 891787499385962504) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599005) (lf 9932996628) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 79170474672144) (lf 5838921751) (lf 5838921751)) (node (lf 56630687883271) (lf 113255335444520) (lf 56630687883271) (lf 56630687883271)) (node (lf 106994141370981130044981282) (lf 13154902084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 16375513130) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 864791189650931766) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408036) (lf 1044943972181205062) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 16375513196) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 972892974139195472) (lf 2617319431)) (node (lf 64324987412501) (lf 14362968150) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 1135039061183922288) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 8560235080896750436360) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 109962102308936) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482909) (lf 927827291588378652) (lf 1482909) (lf 1482909)) (node (lf 8191345281055680184474) (lf 122607492284428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 7969876226739257507860) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 6863008529720864587792) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 7379562416274619760686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 14496292952) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 115461069619256) (lf 3162411) (lf 3162411))) (node (node (lf 56628003282983) (lf 13825065000) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765629642) (lf 918844288031850560) (lf 14765629642) (lf 14765629642)) (node (lf 16175194287) (lf 972892974609006674) (lf 16175194287) (lf 16175194287)) (node (lf 3178841) (lf 1099005860212703274) (lf 3178841) (lf 3178841)))) (node (node (node (lf 22541129293829) (lf 11677491246) (lf 9003056064037875679324) (lf 22541129293829)) (node (lf 1098979476296319124) (lf 119861129461846) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426781003847) (lf 1080981565829988436) (lf 65426781003847) (lf 65426781003847)) (node (lf 15638143161) (lf 13288128524) (lf 15638143161) (lf 15638143161))) (node (node (lf 5570256915) (lf 119857706958938) (lf 5570256915) (lf 5570256915)) (node (lf 1581241) (lf 927837185984806952) (lf 1581241) (lf 1581241)) (node (lf 12839366271999406669852) (lf 14966489108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657969217) (lf 972858890620960788) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875768844) (lf 9298023783451228373008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57730333745221) (lf 7600923348458071916596) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1044926379995160614) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 13288210502) (lf 3391803) (lf 3391803))) (node (node (lf 57728185999369) (lf 138550143057966) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 981890277923520576) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132188991568) (lf 127550597431391) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3473761) (lf 972878680488017976) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 972885277557784644) (lf 1106053)) (node (lf 1974447) (lf 138550679928886) (lf 1974447) (lf 1974447)) (node (lf 63228026200147) (lf 9298086864632337252424) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 9127690248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 927831143905607708) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558581) (lf 7084333436405832597532) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 120959097626716) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846250171) (lf 91269397528596) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 6641530507245635469328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 125907571875973) (lf 105559559241768) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471084095537232) (lf 12819152934) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260681) (lf 134151559610406) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 1134986279256752144) (lf 1564833) (lf 1564833)) (node (lf 1044953874296258756) (lf 981883680853753908) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241481) (lf 990899676537126980) (lf 15638241481) (lf 15638241481)) (node (lf 3260743) (lf 127557442535506) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3219847) (lf 945864778902536262) (lf 872488965)) (node (lf 133602810945683) (lf 131954281152576) (lf 133602810945683) (lf 133602810945683)) (node (lf 1089988771729391762) (lf 119860458373204) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 891787498379329544) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 112163072270400) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109979) (lf 918844285615931420) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 1004418174752014344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549853) (lf 8117315071340380995604) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642887) (lf 7084333429808762830864) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 1135020364117164072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 13288333382) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 111062620389426) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 117658213859356) (lf 4362346513) (lf 4362346513)) (node (lf 120410282221707) (lf 927841585239539766) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441600868452) (lf 1004418179181199434) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 7969876236634862157862) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 1098997064119550032) (lf 10134560903)) (node (lf 1387172460461703188) (lf 16913105020) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 64327403610181) (lf 1080977167783460942) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577798361) (lf 972852293551194120) (lf 16577798361) (lf 16577798361))) (node (node (lf 10035389073414974177288) (lf 13691543648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 532543) (lf 85768350105628) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 122608834625548) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 9002893894868871446548) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 9297978747454954586128) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964805) (lf 927853685101936686) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 14967079004) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 12348915768) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 786472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523139655) (lf 900825485033406528) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1044950569250971730) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 7748515317645549535288) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152082650513412) (lf 12885426211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855638) (lf 14630518874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 1135026961187029076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1108019664322756792) (lf 14496235532) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 864790088797028392) (lf 565315) (lf 565315)) (node (lf 139103053652125) (lf 882786897200971796) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105585) (lf 9003001981259928535060) (lf 2105585) (lf 2105585))) (node (node (lf 10805813397) (lf 900799096754339856) (lf 10805813397) (lf 10805813397)) (node (lf 48933703852041) (lf 864790090944610356) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 1004418177570586674) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 13288439878) (lf 3375425) (lf 3375425))) (node (node (lf 1333122668064743432) (lf 13691682868) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 44535523123217) (lf 981890278326222912) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 990866690986311688) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 1098979471933440056) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7969939303522319876164) (lf 1597573)) (node (lf 1974465) (lf 113262180548666) (lf 1974465) (lf 1974465)) (node (lf 50033618214931) (lf 1080973869248577608) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798484) (lf 7231952413996934955016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 1405154423445291048) (lf 810733700471226396) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549287205854937160) (lf 666607518017028104) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 68727732084845) (lf 107762072190996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 810733704834072708) (lf 8043483056850111528976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412634141899923931268) (lf 109956800512040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106390194929471083827036192) (lf 778282) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195149) (lf 13288128554) (lf 3195149) (lf 3195149))) (node (node (lf 1564827) (lf 9298140877041540218896) (lf 1564827) (lf 1564827)) (node (lf 1044953874296242312) (lf 963869282746941492) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742795) (lf 122608700719172) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 127557845188696) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 108858899562566) (lf 4630618117)) (node (lf 6863008549520194945170) (lf 13422461000) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 981902380201885782) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023667) (lf 8560181037701221892104) (lf 2023667) (lf 2023667))) (node (node (lf 13892722831) (lf 981890277923356707) (lf 13892722831) (lf 13892722831)) (node (lf 16980123835) (lf 8855337961075482624028) (lf 16980123835) (lf 16980123835)) (node (lf 138003542139083) (lf 74774039224328) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 7231952420594004721684) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 7084360451406527102992) (lf 1946378259) (lf 1946378259)) (node (lf 113812943986823) (lf 117654187327528) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892515) (lf 655423) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 120958225186866) (lf 3490077) (lf 3490077))) (node (node (lf 105563922071696) (lf 138548935098396) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478226456770) (lf 864793388674187322) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 111057922941002) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 101160438923306) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 8117540285406610391122) (lf 13355835527)) (node (lf 134702591025331) (lf 13825212494) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995510293) (lf 981897974907617358) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248985305) (lf 9932275724) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731956873) (lf 1080977171206242382) (lf 9731956873) (lf 9731956873)) (node (lf 1581247) (lf 9298122869240100470812) (lf 1581247) (lf 1581247)) (node (lf 68725718605909) (lf 122609640030220) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 1044916484390387732) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 7379562399781945344016) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874311) (lf 981880382318870574) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1564780) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 13153992772) (lf 3277107) (lf 3277107))) (node (node (lf 819750800901554310) (lf 102266258800686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929465358) (lf 112163071623232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 990910671653404760) (lf 62129856946257) (lf 62129856946257)) (node (lf 3490139) (lf 9002893914660080746552) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110510650499205) (lf 1671363) (lf 110510650499205) (lf 110510650499205)) (node (lf 135802102669491) (lf 138554572243056) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 9298140915524447191126) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 16375513100) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 102264245534736) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 98962489376808) (lf 1614019) (lf 1614019)) (node (lf 1135028616763637916) (lf 1004413777510744084) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3195139) (lf 11140415526) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 112159850397712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99135754527527676485877768) (lf 8043681235024925491252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243881) (lf 105015709139000) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506497) (lf 118760812511306) (lf 3506497) (lf 3506497))) (node (node (lf 1433647) (lf 12080382004) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1135012667535917120) (lf 62128917192777) (lf 62128917192777)) (node (lf 8255332435) (lf 91268592222216) (lf 8255332435) (lf 8255332435)) (node (lf 3309923) (lf 8117540271112959230008) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3260777) (lf 990893080339775544) (lf 286725)) (node (lf 11745419407) (lf 109963377180726) (lf 11745419407) (lf 11745419407)) (node (lf 12396644407632502259728) (lf 112163608592456) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960827576454) (lf 1335392) (lf 109960827576454) (lf 109960827576454)) (node (lf 135801968320663) (lf 112160655343644) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 9298239996915272777818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 945857082320945164) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465171) (lf 9664364560) (lf 29139004465171) (lf 29139004465171)) (node (lf 11953940565910847266882) (lf 900822184887795752) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 778331) (lf 972858889748545556) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 111061815083046) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 8043708236831480463376) (lf 221207) (lf 221207)) (node (lf 128107668906183) (lf 981896881033134132) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 1004411581708681284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 14496235600) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3228021) (lf 8560262135479863541828) (lf 1204363)) (node (lf 63225878454323) (lf 109964048269376) (lf 63225878454323) (lf 63225878454323)) (node (lf 102158438020455122562727954) (lf 1080973869248675912) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 8117396129536604045320) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094170578948) (lf 10939531304) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1531963) (lf 7379562406379015110684) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 860288693024784392) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553884) (lf 118757188632596) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 98966516703364) (lf 900799095143464976) (lf 98966516703364) (lf 98966516703364)) (node (lf 47833655336967) (lf 13690994728) (lf 47833655336967) (lf 47833655336967)) (node (lf 876611) (lf 12819300408) (lf 876611) (lf 876611)) (node (lf 3375377) (lf 14764703786) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 95667980976156) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 7084387493895012302902) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 137454927306954) (lf 1004421477447696454) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359055) (lf 134155183489116) (lf 3359055) (lf 3359055)))) (node (node (node (lf 107762072748165) (lf 3473791) (lf 1044943972449714246) (lf 107762072748165)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 1135026966556016730) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 74774039101448) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 112163608395811) (lf 13892968591) (lf 13892968591)) (node (lf 16980123829) (lf 1080976071224852508) (lf 16980123829) (lf 16980123829)) (node (lf 138003407855771) (lf 1564684) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 810727104206766096) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 810743596881182766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 14093639762) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 108863999754296) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 12885426216) (lf 1466531) (lf 1466531)) (node (lf 121509793849541) (lf 102261024522298) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194347) (lf 122610311200848) (lf 16175194347) (lf 16175194347)) (node (lf 3424597) (lf 120952453726250) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1098993765584830546) (lf 1122313)) (node (lf 16443187381) (lf 786516) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587207) (lf 9298239990318203011150) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248887001) (lf 11945787404) (lf 17248887001) (lf 17248887001))) (node (node (lf 3422724115) (lf 131952334995540) (lf 3422724115) (lf 3422724115)) (node (lf 1441222253865320504) (lf 9298239962830412316700) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68725987057693) (lf 14966161420) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 945837292856688660) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 8043645186436697161744) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933703852101) (lf 837768493180338228) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 16376389748) (lf 16577798375) (lf 16577798375)) (node (lf 3178809) (lf 13154222148) (lf 3178809) (lf 3178809))) (node (node (lf 31338833174537) (lf 117659421818926) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 927847082797678656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577312605488510992464) (lf 1044956066809110620) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375457) (lf 8560199078488010473528) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 7969885260326791331908) (lf 155659)) (node (lf 1071961176664227982) (lf 117659958689846) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 8043708267617806041160) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 118756383326216) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 864776894657355804) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 85768349745180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 122609103093823) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 990907372917112844) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 131951059927056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940565910645915652) (lf 112163071459368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1827031) (lf 1044916484390510612) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 120957419880486) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 981863889644453904) (lf 1319067) (lf 1319067)) (node (lf 119310502109321) (lf 927840485727911988) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 1004418178778546244) (lf 15638257865) (lf 15638257865)) (node (lf 3162439) (lf 16375513168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3252619) (lf 9003002007648207601732) (lf 1597587)) (node (lf 100617462112403) (lf 117660629778496) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361344659) (lf 113263388655694) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549813) (lf 882780299124572168) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973575) (lf 864790088998453300) (lf 1140973575) (lf 1140973575)) (node (lf 12550824091) (lf 864776896805077020) (lf 12550824091) (lf 12550824091)) (node (lf 104576584825608357357961290) (lf 1004413776705437704) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719069) (lf 134150351650836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 79171279978512) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768226848834) (lf 981897974504865832) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892581) (lf 13154115652) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 101167015591986) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 13691486236) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 900819987475267638) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639371844329750628) (lf 108858899685446) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3539279) (lf 7231952430489609371686) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 990907372917112912) (lf 4764803079)) (node (lf 64325255864341) (lf 14631403610) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076869) (lf 963883575726997582) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896681) (lf 9002956938666584981512) (lf 16577896681) (lf 16577896681))) (node (node (lf 18143082815497) (lf 113263389204558) (lf 18143082815497) (lf 18143082815497)) (node (lf 2072757) (lf 8855364982673246896156) (lf 2072757) (lf 2072757)) (node (lf 9224371956933029675162) (lf 107758515421196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 8117450179329202356244) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 7379517363785671557136) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 864786791604420654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 14967046232) (lf 7852630117) (lf 7852630117)) (node (lf 3260715) (lf 118759604551736) (lf 3260715) (lf 3260715))) (node (node (lf 30239321546759) (lf 688168) (lf 30239321546759) (lf 30239321546759)) (node (lf 120960038027460) (lf 7600959383852160712768) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943823) (lf 1004421478253002834) (lf 16040943823) (lf 16040943823)) (node (lf 3211609) (lf 7231952437086679138354) (lf 3211609) (lf 3211609)))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 1099005860212736104) (lf 40134926016521)) (node (lf 1499191) (lf 14362083414) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1135024762163740756) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153056760913527000) (lf 13556596748) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5570453523) (lf 119859854442586) (lf 5570453523) (lf 5570453523)) (node (lf 1581217) (lf 981880382318559272) (lf 1581217) (lf 1581217)) (node (lf 12839492374438441861148) (lf 1004393986301149204) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657838145) (lf 9002983966861419020308) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361557) (lf 918844284810625040) (lf 10537361557) (lf 10537361557)) (node (lf 48933166948361) (lf 864790090139303988) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 105015708942378) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 118760544075846) (lf 3506491) (lf 3506491))) (node (node (lf 1333096278779019272) (lf 100067638165556) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8781650092016033906830) (lf 105559559405632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 9126903816) (lf 16175194345) (lf 16175194345)) (node (lf 3490145) (lf 990893079265935416) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1044942872669454404) (lf 1138821)) (node (lf 12953444497) (lf 105565599039546) (lf 12953444497) (lf 12953444497)) (node (lf 50033483997203) (lf 963880277192114248) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 134149546344456) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 89620667334684) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813353) (lf 7084360458003596869660) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 127556167467103) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 9932455956) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156100) (lf 7084252365015470014480) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 125907840311429) (lf 1080969471201902632) (lf 125907840311429) (lf 125907840311429)) (node (lf 106389051217826615441096736) (lf 11140849702) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293449) (lf 11945787434) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 963849491537641488) (lf 1826977) (lf 1826977)) (node (lf 972888033719779464) (lf 98962489638964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175145161) (lf 1004423676336767044) (lf 16175145161) (lf 16175145161)) (node (lf 3342663) (lf 14093746258) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 972886377069412422) (lf 1409359877)) (node (lf 102816619585683) (lf 138551351017536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 13690994772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896983) (lf 7748524298456525225992) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956875) (lf 927847087293972544) (lf 9731956875) (lf 9731956875)) (node (lf 1126004372998078618) (lf 7600959364060951412764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733439179) (lf 972852292678778888) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 81369229508628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 7379481334988652527632) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 6443139112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 14966898758) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 11946033202) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 119857237147676) (lf 6509830161) (lf 6509830161)) (node (lf 129206375243915) (lf 100062001266742) (lf 129206375243915) (lf 129206375243915)) (node (lf 1957999) (lf 1004421477716131914) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 891803991053746214) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208302727) (lf 864770297587589136) (lf 1098999263142838352) (lf 11208302727)) (node (lf 1387172460663054356) (lf 13825114190) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 48933972254741) (lf 1135020364117213262) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577798329) (lf 9002983960264349253640) (lf 16577798329) (lf 16577798329))) (node (node (lf 10035389081661512728588) (lf 131955086876784) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 516155) (lf 1080949679992766492) (lf 516155) (lf 516155)) (node (lf 53332555817045) (lf 122609103093772) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023663) (lf 945837291111841812) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 7084387473004291375120) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 112161863761966) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 15570821224) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 134152767569976) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 16107044904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 8855337980866691924032) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 115455969452114) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 7969876246530466807864) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083120300038) (lf 12886237248) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407757334) (lf 138553095848026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 131948912312404) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760108089528) (lf 14764703756) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14161191059) (lf 85771570872336) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 112162266054696) (lf 581699) (lf 581699)) (node (lf 138553297944780) (lf 1004410478975811604) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105537) (lf 1044916484659019796) (lf 2105537) (lf 2105537))) (node (node (lf 121506840682645) (lf 8855337954478412857360) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874249) (lf 8855301945472603127860) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1004421476105519154) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 134153707094086) (lf 3408193) (lf 3408193))) (node (node (lf 58827831894059) (lf 113261777895476) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 8855419045659984740416) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251)) (node (lf 3195235) (lf 7969939296925250109496) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 8117513256112264724548) (lf 1138823)) (node (lf 1974417) (lf 12482936890) (lf 1974417) (lf 1974417)) (node (lf 63227757748243) (lf 1135017065582329928) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936101522781667380) (lf 7305739390291907379208) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9887580933094851559428) (lf 105564055535656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416639157) (lf 8043591149838238384156) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054346977352) (lf 1004384089891045384) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 70926889558109) (lf 108861583835156) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85771907383428) (lf 702640713149677584) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 109957605818408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876645) (lf 1826858) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 13556596778) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 1080943082923098128) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 981883681256456244) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1099000917779185732) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 14496399448) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 8560235114981610897478) (lf 4630683653)) (node (lf 8929061901273753084066) (lf 117661166649416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610195) (lf 117661435166806) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023655) (lf 891787500258377736) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 981890277923381312) (lf 11745222795) (lf 11745222795)) (node (lf 1532085) (lf 9298059818845317169180) (lf 1532085) (lf 1532085)) (node (lf 121510733373595) (lf 122604674187272) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 7748461254658811691028) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 7379508356586416799760) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 119853210615848) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1564752) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 127555295051826) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 11677319208) (lf 319523) (lf 319523)) (node (lf 8043708269824413548682) (lf 8043645209526441345082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 122609103372362) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 945857082320945194) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 89619862028304) (lf 972892975481421906) (lf 11208417415)) (node (lf 12148170901) (lf 131955220676686) (lf 12148170901) (lf 12148170901)) (node (lf 64327672045589) (lf 8855419053356566134862) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248985273) (lf 945837291111350284) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805715081) (lf 1135020366734786638) (lf 10805715081) (lf 10805715081)) (node (lf 1564859) (lf 981870487116922908) (lf 1564859) (lf 1564859)) (node (lf 51133398294557) (lf 118753631862796) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 1098959680724140052) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069837) (lf 918839886764048400) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535120453641) (lf 95663954755630) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 884831) (lf 7047274567) (lf 7047274567)) (node (lf 3326259) (lf 115461874925636) (lf 3326259) (lf 3326259))) (node (node (lf 1035927981531652258) (lf 105564793733166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929432590) (lf 963882483328925760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 1004423677678944344) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539291) (lf 891813886658396216) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79174032212100) (lf 13825761358) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107859607) (lf 783712100156768284) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1080981565830070358) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 828753594659684364) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 105562780467216) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 1080962874132037672) (lf 1630403) (lf 1630403)) (node (lf 1135028616763637916) (lf 122605479264276) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 112159850496016) (lf 270363) (lf 270363)) (node (lf 99135754527527676485861384) (lf 900818887963639860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227497) (lf 1004418177973239864) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522881) (lf 127556905664586) (lf 3522881) (lf 3522881))) (node (node (lf 25841409253391) (lf 131953475846196) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 9298239982621621616704) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 9127149576) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 8560262128882793775160) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p35857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90221cc303087110ce181843283bb07140ee434d85fe0d32247c50f091d1236287848c8917143c245428985c20a22146c2e1051909160e38244847f071c11f4243838e090a1a7c2ff069d0d2e17f834a868f0bfc1a3434985fe0d221e0c30107810f0e18083c2886f0c0c21b44878a1e121a244c50f0911134e28684d2899f143426744cd8a1a1332268c50d09a1467617f919ca2db0c0c8b650c38a1e430a873c1c721cd433617090cc8b6307142d851b7808a424a8dac8250c4146ce0bd8088a3633d148d7c4611ead46b62f18f4a83c315d40f051ab89c645ea8d4c03f0619396608a8e5906191d2641887488ec720c43b151a78c420c348d2c78b1055468e073917ca3431cdc415519f8ae615ac338420d8dc208340d5519d80c615d41a740bf818602fc018430d85ea0c328cdc5050dde14628b2d18b0be53ed67da843f08b211547654fb59f6a11342248ecc9f6b3b84230901c9d6745944e44435860610d2758ceb11f6a11847594eb188b21154758519989ca45ea8cbc1b1232b04fc0b35193889a407a8c8c155016e06aa8c7c1b30fe6059c39fc7810e7d45ee0dc917aa31b0514342840f09651476282851c863f010c18f518b8b92171c2a251898a0a06cc2728518a30f010403f51858eb61e0a8c1ced52056110481151819dea40bc2259062a2ff1b1c36786b6a2fb0bd401f81131cb20c3221ac613020210d28bdc5050dde146487982eaa2f3167c047852d03f21ffc3a9c7730ea50c861e38320a2ef03dc21b5175804201fa8b9c4410896353c1c78d30a2e335546a4843b1a9d45be02b81e2a2db14342878430a2d715cc2b786e08453070c1145169860603dc21a4e51a2d2392c2208e50a2d3114c2238e48a1d71bcc8755167860610d28b2ca070532289a8b1c58900ea458640487178fca1c5a8afc041010920660e2856b03bd1d5640c8754a2bb02c4102515b8a5a075c38687fea2b345348a951578baa17442a2515588ce1272184c2f50611454e0e0808f03f545461b8854d0619453e2cf81c1011e44b40fd914da14e1c6a8a5c6cf0d8a19da8a4c6e50d49451e16f86050c120ada84dc2f90b42426c8a15145807a45028a1c1c1012607ea8a0c551061d1d362a8859f05ea0704047803d03f61d34187478b8fca1e2a39bc7e50e6d44fe2f885ef0dc139663c687398ee61ce2727ce5908be111c7274e599c96113472c513d8a7214ec34c50818aea420289dc10b02cd44e636a86d10d9e076c14881a1041d44de2df82db0162080a89ac6e905d144ce28286eb0806146a898c2f50aa20c2a897c0d112fd44b604790dea25717e422c80e7022608a43ad8730a253440437886e0a24f0bfc288850f069d449632b86690dc1448e22c8112a243024c0fc475b90661d6a88fc0bd01c144767a281e71e05416e7b3854f1ed1406688e90190aa6416a88ec54f0aa2406a88dc101087109d616c8274a23319e43c251178926292a838c2d520e1445601c830aa2270bfc02e80c7069d07860e2806304120782888c2792101443e2498a6aa21b100c1fb897aa1e30b5437590f121ee442e3ba910990861d52883c195034e0382882c7e9220720ec39d51018d121a1c2a250ff8b46176287ec1c503c142060e29080a1f7050425a50f98b7e17aa87bc5bf039608121f5c511018e0faa87ac505037241c428d90f38efa1fbe3f887eea1e30b6414c907083170b640e585bf040a062c13b50ef8d0a051415550ed85be1a54875c5c70dc143a628682df0d2e1b82873c6130202090286dc52d21b616ca388c56300a20cd233cc8350e2119d633c86c70ce9439637986b6a1c7148c2d750e18d4216ca86fc03501a2028a86ec52d21b7202c41987f4a1b31a8422f8622a1af178c86ac59d0b5d434e2cf85aea1a30c2c2d990cb8f0e203e417880e8e9b432c3a650cf901616ba382c7051052188a866c64d026e0a327ffc3691ffd1e6e3cd90cb90661e0a864c01f002e020a863c553007e118418750c5889a03a408a50c38c9a04dc24547298d4a036441c883b0e511cd640b8734a1831e6c419871aa17f193c32d86e0a17b059405441278726021a090c68b099d022609380190241021e0448015010d42ee32a85b58cce1b822d8c56b04fe017c0f1451f8b6a147c2d850b9a166047285bc59d0b6542d617e838d063d42c62a285d90c0a1b82003c007000a42c2859c0f301e206aa1f5c5d707d5428628885d707dd0c6e17e831a8013002400190a0a16317e411447478a220faa386c70d0e8d425684a874c9033210c40c50af90661e6a3c7c2fd06411bee37d878ea15b03d409150ab8f1e20cc400509385fa424a854c59f0b3a3c7a853c8330e9942963c8879ca13b167c84e47c18e0a1f02851c0090002200e2af83328dff1bfc401475d8e0a1d72746c03500723a323c8c6ff0f2142862ce83a8a13f0bf418f509d901616ca84dc3a921331c243a850978f364256419880aa12715641905091806a39c23d1c0f502491c2638487a2a11f39ac2ab8e788e8b20cc3a2508d8ac21622845c7ed0e5720743955089837605f2843c131026a00c2842c133025e00c2841c0b101b1420603181e2a0ff14341d683ea85d70b54175507d84b603d4120507b980e100c4b7507987fa0fcc6175077887a113c7715075a0e641d401a8e5ca0eb37dc839c037007637ba838c1b905d1) (ReplayFast.packedGroup 6 0x49f638587aea38f471c06c527b8d8a1b24268927983361d1a93bc73d0edd49d6026856122691cee273873aa4e705042595271833613423fbc6ff0fed49be051926d8e4a1e320fdc1fb009a49ae3838750827b041c09e52698f3e1c02933c58924cb1bfc3c252638082048a930c041228200c292fd14100fd4976021831aa3db1a2c8f6525b903242041cd5259a166048a92bc7cb0fd5495619c8394a4a71f5c3f45251881e12ba927c2eb02d2493639e877ca49702cc06b4147828e052401852498c0e45a2923c1ab0506083a922c58300de1cba921c5b324831c9440a523fa1f244ca91ec6450dc148ee2e283dc8c1b183437052398b8a080a91bc77d0fde147291ac03d014d48ce02c8080a46304fc0b4522f8162035a916c6d7041d48ae27386e70a3543e63f6881b0e561f9c88480b10b7e43e441881eb01b148a609f867f0559489e2ac909ea44b0bac911c6a7244320a43bb44758f9611d28ebc1b923ad473e8e785e8a43f1bfc406521d873e0f7290dd08b0a394866842828ea42f02d41ef52158362139c90852138d2e134a09ec13d02cd18e631d812d08e9170e33f813f05ae139c37381b30a0a1f9c3f4876b220620a415682ab02ce05a435386a521a2023c2cf85f901ce16bc40590a70eb61fd40fc82290c72170c3fd52118806475a8eac5bd23a9483e05983df06ca17aa906c2eb23be035a905c5bf23c620842f4473f8e7e20fa904c1450d0a0ab2903c145096948162b5920380ae43f2900c5cd0be547fe2b590fca3fb1ba417551fb8b7a0f728fcc06f01b1404e2269012a3ef0c141e851f58aea0d328f9c19b01c147c60a084e123df19f425a51ed875a13428f5c3b1013147a61d683eaa3cf055c34b84d0a3cb0ce41f445ed86720fb436b848c8bcf17b435d85e6a3c706c48f0c6ed05d5477e396877ca3bb1bbc17551dba20a05a28ecc7ef0eb1475e37782eb21e6146a8eac0b307b9474e40d85ea90431dfc41051d1820a05f28e7d1c90a3947360a0867d081e12ca8e5c51b23931fbc40f51c78f4e1c9a8e2c21b010d470e2e28204a38315ac8b7472f81b21cbc2f551bf8f7646d28d3c67d09651ffe41487fea32320a43f4518da266460e84580d8a2f3167c8a9915d8ea61d0a8a8c3d107960eb427d514180a601540d551358e0e1d023fec18d0ff91cbe3978820a257172c1f651238aa6469a890c5cb0be5445619c848ca1f702cc06c50f58dce139c28c50eb9bee113470b47718ee21fca870c1010c26090a86cc01500420492868c6a50a9e1a9a106c2e3041942f60e09178a1370bd48685083838644aa425cfb52305212601b9122908f00ec85e48458a9e4362421c54f21c1210616a90f4907714348c848398a0e463241ac03922a11a2634490ea9067024c84d432186020c82418c2db22b920be16a9134903b0bd48a0480385ea44523f8c5a122411f9628390fa8fbb0bdc401420385b6080a0fdc1c103f507e60e081f88f0306d4841451b8a0a146a197c2f7065d0cd617b833484ef0b6413b41d7837e075a0eac1bf03a907660df81d8840b0b6c10243a985f20ea2100c2db040108ae0e1822a85d30b5417442e785aa0b9a172c2d505c90c2e17a830a860f0bd4183430f85ea0c3a212c2fb08490cc617b833086670bdc199433785ee0cda211c2fb084510a617d84288963141c25844b58a0e12d21eec50b07b912be28384ae8e171e04385477f8f021dfa3b8c7810ee11cbe3c0872e831b1fc40c6473d8fe21cf23d6c7f10f591dce3f887dc8e5b1fc439640138ee6004a392c7730e491c663b987188ebf1dcc3af47078fca1c1a3e9c7e50fa51ee63f287b88e471f9439147c38fca1f0a40dc81d10351eae40e87aa8eaf20743ab474b903a1d2a3e3c8310f8d1d8641887608f9720c43e5479990621e62414c83b10711f5e41d87d68edb20ec3b647fb90861fea3eac8430fa91e9e42187a68ed7210c3b54817902e20a23f1c8170fc51f4640b87d08fc320bc3f047b5905e1ed23cfc82f0f3d1c7e417871e8f9f20d43e747b3906a1eca3fac8330fe91be641986f88f7720cc3dd46c3908e1b0a411c84b0d851ffe42286c28ffb212436147fb90821b0a300c8230c0114b63fd852c8ff31fe429647f78fee14b23fac7f50a591d0e3ff852c8e831ff4296418d8e820632385c7430319004e38580128e0f1c1c00947038e06004a380c70100251bf637e80128df31be4009473b8366141428d87e910761cec09f8167107219fc35287e710861dac12682aaa37b0f441e151bb808a1e3a155c2d705550ab616b82ac8967141c25944738a1211ca238c50908e111d6284847487b7142c1ed43df8a160f7a1d3c2f9074d0eae17c83aa874b0be41d2442785f6109a28cc5050a31145628285148a2f141428b507788ae41da8cdc1b923350c7e17e831e82431434090516f838a45ba8bbc30322ed44462ba9110a26706dc89950718dde41c28a1c5a12285446e309911aa18f0bd486350ef85ae43ba388c2f70e2146e62ab90b4841f0b8c10743ef8a220fba18ec2fd0639132e28684ca86330bf418c43c586020f121dfc301077d0ef618083bca0fb071c83e43e98a220fa21f3c51107cd0fb628883ec85170b84145428f85c20a3a148c2e1052110c61818430856f0b7c15b41e3838a078a0efc1c503bd07960e281e4847b071c11e4241838e)) (q (ReplayFast.packedGroup 6 0x105c1a58e9f0abe0d940278335118e4c52193d08f064e37dc9be8ea28e1b02449a043278a6614c42a3852f0066006400b801501d24dfc2fb870d1c2a37bc19387c50f761ce43a98825105a091c1268e0104860a9c9708dfe905b38542fb90c50c4621140ad869b0a023842193c2fb084a109c23284a7069a0f0c7038e090abe02442ce8c0311a20c9c89a470d8a66151c297882d0e1a17dc07485470a5e4df49c4824d25da1f0c7329386a7134df479b535d8abe0d940278332a68316741d452ed905646d27b5c55f06ca4d72386c52f0e1a07b40f58f6b1eaa4e247894f6b83d607b42fb80e90a6614c42a3852f26fa4d047b5824325da09e47a553418a6614bc12081e325db09647804f6b83d607b473282fb25da1d443e18425084e1194253834d07863daa976c2a725c24e2c13c8f188e1b14bc2a385f701d214cc29882fb25da091c127824104861c343e28425084e1194253834d078639947b5c2a71e8e3dac13c8f051e3a23442b093408e1b0a9c13787530e1a456c9c582791eaa4b8478c538b854e3c4c9708efca70f1094232834d1ed94bb6074938725da20aa9c3c547236b17dc3104e6586ca300a416d1b505f617dc732938710594e2613c81e2905b17dc4168620a70f0bec2fb8e6501d24dea947c2590481456e2b0928e9ccb091c12782411cf639a413782791cc639940df856103d601342cf915aa36b46d49c2c24d1ccd46d62fb80e9270a07ac7318e6703c609bc114875b23694e1658e83771ce14e0e2af83650b114e061bb85e30b0d4dfe70b8f8f26fb0ddc601537984f20902847ceab1f5600cc00c80151f5214cc2a3852f211e03a417d8e1326f2091c126824f1e7e3d4c120824304f20a9c7888f29037e01342cf808f24d6454a9bcce130bee03a49bc84250f8a1eec39c8825218a188c422815b0d3614047d1537988ca0d347b993791f154dee39c8112a6f30d7c60152a58c9a4a929bbc347069e01641ce41d184d60b7c16e817b26ed073e0df81cf03a244d2927c1b1249d4dd60779374a6ef1ad416953758bfe109a9b9c59f0b654dc69b888130b654dc63c590c6a6df0d44043536d861e432c2d7536b85be0b8412f9286a6d3087c2cc536785c60b7411053658b3e210a9b1c4a907554d76027935ca6c3157c2f19360a16f029c27090b6a6c30d742c3535f80e645842c3535d87aa0cca851c091075100261ea8009214a428a9adc55f0b0d4d569aa8812a6b3490485b53578a92157c1ae85e30b0e487c2d753558e464ca2992d0a50751345668a932525821b7c366935385c60b7488385f304414d4600a909ea69f1d4439192e2a69b0b8c16e910704414d2e05a90f0a693181c8b3534781d2044a9a2c021002a09ac09152f581ce03a469092f51a894d0e23291668e0b1c143ca53418b4245748a1533f83da00e43c6871900e94cf66ab854d1a594cee0bd811ea67303bc37c53378bf2205c3105331a662202299ac4b708614b169628af2a34711848d15333802a0084091532f85be0b84171932f03b94cc63c5830aa65f0084122853b03bd4cb6092932b85a218ca994c08f01451fde3fb8588a64f167c3fa5325a626345218ec01506394c8e2d083a8a64300dc674531f848e0a9298ec0e7049a4bf48d08848a5fb152c12692fca637109498cc7c10f294c5e28580b503194c563c886fca5fb17e497e531385c20b8c40c53118b2e19ba987c385063d4c362ab91baa617157c19753098bc616ba983c477260b01641a65303812616841d553018122437a97fc091014d4bf622c8620a5f70e3418c52f9871a4bde2ab8318a5eb0b7c17092f38202184c12252f18722010c18e51b9808a46e2977c5f901ce4baa976c73702254bae08992e9a3421882973c609047d4b9692080a6a5c7023c05352e18b3e454a96fc3650abe013c19a52dd8ab20c7a96dc47722d14b662b4834ca5af17fc0778424a5ab03dc09152d38ab24b461c7831ea59f1a6c0ad82d2a5930e4496452cd8bf21882965cafb05322dba964c557063d4b1e3039176a58b270414c89f0a5870b8416e82a4a5830b8417192bf80ae0772906c2d70cfe1fea609c6ed036a48324bbc977182630441fd89749827100c1fb897092ef25dc60983f9184d1836308860ca57b19fc35352bb8df21cc408952b98332134a91dc0b524754ade0c480d8812b02541e55289836e02cc944851ca56b055c34b84cea5031b9c94052b3816e02e401851dfa3be0ba2958c13f0cfe0aaa957c64b05214ab637384d90a354aae37792aaa49706dc1fc924aa55706dc1ff851c84ef18ec0968276a553139c59d422fa10a00c4117828ca54f138426f8c78a3b7476c28c52a5826e123a4dec4d913794a8e07f80fb03554a862c1837ca53f295427389aea53b175c06383eca34b154c18591a50c3947ae06091eaa4ff04b493f529b82ea42ca94cc04502454a5e156876d8eda1dda933d267061547760dc91dca40f1a149035295836a44dc37691090eea0ba2949c14109be44ea91fc6e5036e100c271923ea523422c06b4275825a18ec0c6876504e94a2e945815104794a3e02681d6a517439c945823ea51b19f43535277a4ee059a945c611099d4a261ee87ab8f561fb2943c0f504794a163b590eea50704dc24652818a3246468c886a4a4ff18ec13a527b876a055426847a9875a49ea23ac4750f51) (q (ReplayFast.packedGroup 6 0x10446228011007a356c2a68443061e1e2440b852509da0f2461b8d9f89b218726cbc50f0a224e92276c03d0a9a110c18787890fc6205c3c687250f061eec2868511084e003c07184ed185b0f2461644ed8082019c24884ec8d3f056c1fc80a089db1874310869f048e04740ad80a109da362e1fc80b3036e486c06c4d69874210440088443095214345324011a70e356c6c58d9f1b1e152c2fb84451ad2365c25482f9108a1e8438487c10e8200442134d698a1e14442b0855f1ad246746c34d9d82c6033c9ef80a09b2f16746ce4c4587421ff636584ad8db219ba255c4ad09561ff2620c041187b015c04248d38a1e14349c648d181ea090a208c3cd270e374c6ad86dd0d96143c2868deb1b8e17cc2f18c451882103c61c43a19ab633b49f28db9216e365c1e4803d1ab615349c48dd301220be4287850d0a2210446198c3518562344187841b083a0e843c186f90fea01241958daa882300f46ad93891ba6024436e86cb0a1e37ac208840f11a617cc62048d38bc6371a208c59d0a9a0be4287850d11a630f41d58411215e1c243c1880b0e820c2c2bd85aea16f36e404893890da60f249f3854d007a4fa485b8dc306d20c2c3c68725014e143426f84e5188542de9c490b71bb14fa6221858aa7cf4e24369850d1b1e12a42c58c4309c6139462382d1158536e69c48db51b72362c221850d079e30d461b84d909b630ec1688ac0a7cb0f348db53e38dfe161285bc03d061e1e0c3c68787215e1c9440790b69b5715748938daaa7c3182407a8263048542de048859d0756024485b481da5c649b440e53dfa73601ca199c0510ac60cca9eec5ff084943162fb93af21894f6e287838f09494f66287850d086645b4010853b224d4f5e38093d58f3e1c324c2c50f0a1a14444c2840f130d4f4e0ad8088a7a31a8462b53cd8a1e14449e653cf87ee31ca9e6c059070a0d229e5c0d107aa261a9e4c69b09f6056c05353c78a7e10e29bdd37b0f194f162868ad918ea136c63c53c38c12090a9dec3c727794f06068891a88df1ad427d43d98d3613ea1ebc46f08da0f641eb87fca77f03441ea8904a77b143428883bf077a005c298878ea7770fdc52953b98a224ede5338a5707ee29a29d6c50d27594ed6287850d26d94ece1688088a763044c9d7d1a10c4529de4de92a714ea139c53b52a789b64a9a9d6ca6514ce136c4d953ab8c1218ca9d4c197033e05f291cc0b524714e9e147823ea74b0e249b153a38a1e144452c8a6f07ee29c29d0c1b3273f4e4c28d47cf8f9e1e129cec0e90bee44d29cdc71f0e254e6637685bd036a0fec9cbd1d305d14e56375840322664e4e8e485eaa7231c7c380538f8dda0b9a8e9d1d30ef5488691086a4a71b03dc21c538b84f20a929c3c50f0a1a4e1a9c4c60722d94e1e07b8432999b3374666936d8606446a9b1c05906912b4e26c8ad2a44b1ba433e9224a4cb15449b651f580c647d24dec9b7137a26e28f9c6f50ced45e693285869caf063c8f948cb80a20752422c09126c520ae700824d1bed209615392e0864f010c1938e168e6315a41a5452d8e6a1c82196c3d513050c9e72b844d0bee03a4193804300320bec196853b0aba38542a788cb0e6210943df87c10f761e7c41288451c220f1c7058e090b3a1c3429683d5037e381c2ba8dfc8e6311342fb80e90626010c019801508ca1cc4412882b215e1cdc86281651c220f1c8bc473188ca0c4c0218033002a21140898e110e620f1c85791799c16382438683d307aa0d2470348cb8a9e091c1268e0104860a9c6ff81c122f10cb6021832d1c291fe6408851e865b153c72b844d0bee03a41938313008600cc00a82fb270e4e2c70883c71c16382404893890e1a1e943d090af0f3e1c943e0880b014610942d7846508020d344658e0700260cb43fc538b889a03a40b2884310261cdc087538987a60f541a58e06a70f010c2cf8dfe864f0c9c72b537f8dea19bc976c6d70be5395e02180451bed162e20684d50b151a2634584ca8b17132c2548c34864f0c5418c8043064e0e342c58e570882292a2c5c44d14950c9e0748327089a162c3df880f0086385470986890bc6382a344c043002e30e4709854b1c2a382c34490eb8dea17ca344c5cb0b8e0f0486b8e088b17010c70a8e130bee005c00a8425084e11942538e0b0bc630e42c590eb0be6172c34483bf1c1143ae35984f68d13172c2e4834f18560f54703458b894e38546508ca51c221a842548c3b1c1245fc34483c2864f010c70b43178bfe42f218ac043008a0c142ac8317062a155c19390eb002a005c019858b25da4df62268e7ca5db005400b80330b16111c220844d1f563eb47d38fa11ac6359c29885470a5e4df47c183c3097a4dfc0f681eb1eae4bb478a537f9f1e0ddc58c537da6fa1c9440a90d71f1d4df604890df1f1d4d0606880a8a11f0244051458b8b163aaa3a9c7c50dea1b822c5cdf70a8e14bc72e87531d5a3abc298852f087e11147508ea71d520f0c1e084bd094e4d042fb852f211e162a9a0cced19d207b40f58e9b1d2a4bb60f190fd04120a0433586e0a11f0f4c40088090df61eec391935d1d3e0d342328ea30852003c86f458b8a8e3a8c1bb85e30b15399627b814d0a01231e27b8501105b053426947c58c8212923a9cead0ea642bc40590d71d451d4e2ce809105f61c341d583d3081e) (ReplayFast.packedGroup 6 0x326c13a89931b26119c88d8cef0a1e305c13a83230af20e5264dc579001233424c9d27d1a624c9c13a86dd0d9614442bc899306ca013c64d911b006e32c42a485f31a864d842f1880918aa31dc38b83f900e532c664d899325a64c9c6e4911b020a09d40d48197033e038465883d5197e4ef40be8ce722e237aa65fd33f19ad32c6288898301a2332a64dc5792595264e96985791326002464d4993a5a6446c6588579197e35a42f18cb10352065c2888c5518ee0fe40708992a6af2cb459b83f716714cfe068892ca64f49f499386651a554c9e0f68d3125a63292965c009199549f68b6827506ae15342bc8ccb001200ec88d80e9061a1e3439c810f0a1a056c2378ccb02ca35528b9cc5518ee0fe44c94b63a5962d8a8b8c1652781456e2898ad4a237446c8ad8d3108c2359a8add15b22db4e246a4515ba236112c698511ba23614cc2ac916d1ace11346a4511ba2364b4418f91731a9e352422c93891acd446e13a81a9032e14442bc911b277a35a40708ca5199634ec6b090b71a85446e88d8d55088e352288dd3891aaa117c6b350df88a6111c6e750b781a20f542f1898a9b8f009c1e242758a1e144413a43c987020f226e0d351069136fe4ea89d10926273a6dcc351010936ae07484410225367e22686209b3b0fc45994d6b8a1e14441c083469ad31b7436585f29a2309e4686c2ed054933fe12d90ac8743143c28883a08e331c643cb4cfd98a2138c6304cc58012331267bc8010b0933be1b083571b25311637d871087b307042a49326801333b46b080091ab61b7436583d91aaa4e1c6228d4f22e217cc6a185e30a2631da622cd5b1a3e0f646aa8cef1a62167c2a48d432612204c391912d188933be2cf808f0a920bd401e8cef1ace4e1c6a48443228a1d343c1878d0f0e0a9c3dd8725101e4f8405385b31a4a13849ba43dd89c2139c63843d99a3e4ef4698803d0a920f742cf808f007a0f62678c6a10c3933be17a845b26ca432c8a24cc18b3e4d5a657c78d0e4a4ca264fc2ed0441323e1238088988b4f6c6524c2d87aa0cca2c5c30f0a4749b405343d98a1a0f62008d3e30f0900260088d3b001235849c38d5b0a921b743658d430be6435c2c585231016204c857878b0e1a0f741ea8d31130b4f3469b4845808245d409147fd82f61a7e132808887b31e343c38725101e029c2d9815b07b117060ad84fa8b1702442a490d72482437a291c5490a1e32bc65a8cb1012216742f190d71016204c85787230e1a0eac84783f918ee103c63f40099a7600d401e8d611ab634c40048ca489db15341ee441182f614342374009a79a34dc6a1835d00110f76185837106ae0db41b48da11962365c6e243a18ac2157c13acd19233a34da0ead3d3014d03b60dc86ef05d243cc8cd40eba4da0c2a008ccfd0022356c1ee8cff07aa0d7468885490bc61c349f1879c802333f46ad8cfb01d6004467b8d110a22143c8ce8cef279a327c02681eb006a4f6468281bf01220be41ee85490b3a03b4400938119fd03b637c84210fe9004667e80eb0a22143c67d919d19de06fc17c8d5b07ba153401e80ed06161e2c688859d03aa1d0434d85f522da341420a801083ab1e1c407854d0b3a16b42f18cfe8023004467e8d5b007a15341878783215e02441d4878d0e4a0c1436e86cb0a1a17cc67f83cb0bc613f434f8c4881db143c288835106e20d2402c8c9e81d733ec0758cf7279a327c6ad86dd03521b2c0cb850d19fe038468885f301a2178c4cd40eb9ab603b468480910a9a00f41b680ea81db33ec0488d97193e00d40768cf706e21534075c30b0f0642bc0ea83aa8023356c2878511074200446868cfd1a26152c0758cf7007a116c187878d0e321ff413a8cfb233a365c6778c9f009a0dc40f5807484eb344c6868cf708b6152c01e830f0f0642bc0488275074e0f5467f427588b6152c01e830f0f12205c287850d09523414181911b04ea33c21eec50f0a2215842af8cef233a33ea13ac5f90c3a1a8468840eb9ab61b2c36c866f01d6341425480ec83ab167468840ed8352065c2868cff03aa09d467d93cd193e03841bb80ec84eb1434288835d07aa303a0eaccff0352065c286851107020e3c67d8c9f01c24f2a075c2fd01220be4287850d223633c48b68433038614ec29980e300424b448938c9f19f633fc01a83d5009e1bf43c8935c80230e840d481970a1a14442088011270e03ac3fe83c907020e3c07081d51b86368c65a83d501a2260c4c484d7130d07561d08411002203ac3fe83c903aa111413a43c98a1e129213acdcb0352065c1c0838f1b66038466083d501a226120eac3a1082203ac36983cd0b15058e65a93cd1b4503b6068897281d74e1c6da8dc1088a1b4c36586b71b7e0f343508c3a802310441d0801101d634ec6ad854d270e352401e8443108a1e6c18740eba70e03ac6da859d1bb103ae292852308220e84008803d1ab6153428785030a22110c18787830f1a1eec3928d69191e37042768caf06e231149ba8423084e003c00680eb01da30b42e081d51ad6467413a81630792033405143c9a4fa0f720b1c03d02c6033c05042758352065c06883c901c20e644b741d586e21e0c3a2803d03d6456c0ea8d9d267e02d413a4c2d8a1a14446164c45888631141e48c36988b00f42a68443061e1e2440b85251b3d13b61d08d691b82)))) (q (q (ReplayFast.packedGroup 6 0x521e29d853f0bb1521627a915aa9070a34145813321f9520636886d7047251fea3f829096af13a45ab513b827e44eaa3fc199056d51f619c8486a8f707140e3828aa8f3483433f88370d4949de958813f24ed49f62e9927c9da73b9c21e8ed2a8ef1b7c36e90b3023d51d62458487026a0d2aa39c30305fe121aa38c1c70606184c2a2546f860a0f2aa36c231051951ae1268f3aa8cb1b2436b9464a8d30d3ca33c06105215196314829f0ce5051634281450965518e843848ca8c3088c30a416982d2145aa24c48d2892121aa2fd053202a0d5c81b539189a6066424743df816a04b609683dea51b19f40a08b578d4a1cfe39f81668fff1ffc94643df864a18ec1ef40a7a722029a5aacb5707f22d52a2ec02700420322a2dc13705215166a288f3306ca20aaa2bc12d08e5463e8c7851aa8a33aaca288faaa8ab3e3c751824d1e6d05a6882816885730ae4a29c24504d951461268f3e858f0d4c7b242bd857a0b1c12144758dce138c28c43df88ea0f7aa27d3cb1f1551360dd8884a897139c0765449826210da9e5d3cb1eb9511e26884cb02a2459aa22c6eb0a39510e3758514a88346741cc543f9c163d741b88f8aa87b42cc09c543b81fa06aaa1cc157029e10da81ec137051d020601080809c8f391c82c83652079232e2b188caa86f0d8c81d543581fa5072417c1b1105d505e3eb877682db19b4a0b416b82d605fc0b6473b8dce1cea9f5d42100c6175c9f55433972225241fc8ba2a86313541e84931926224aca17c3f7125d50b602f81e2a857093474b4f339eee3a7c1268f32a8534384148542789e21adaa12d425284e0dd41b38e04a84f3d741b78e0aa84b383c7c3836b1ec1508e0ab82b6a843018c87e540d80be5032a00c04d280120ae4158e16a813382ca048f5ca83f2fc40768c7688ff018423f834ca83b0abc121541b9da24e9477c5419802e007c04254178cca156aa0ac05700aa0a42a09cf8f04963cdaa03cf45280e380aa08ce95281f093477f540d84fe078aa05c3551ed948de0dc9236a8130d647b6540786b23d1aa02c0371c0948de37780a9a46e41c2052d2a30871000e05480030149500601c9400a8070e2c02c8730a80301cc88cd11910054ffe02c834aa2f345e4185520f8802483a862c44d21894bbe12792eea137154484d53df836a4f7a6e9c4d71ba533c62a78cf0a70315249c05341806a4d02984c54926114ff61358088a5130fe4944520b8dda482a841c24d21052b462a68ad0a1af152486b531785b64c5a917c1b5245d48460db9210a39b137c8e650f785b643da8fec1b123f948ae0d9922aa3db13c48f6514585ea451241ac2f510691fc60e087f09f6f157c2b08fb6a7f70d741b48f58a7f33c5474a84611e054fde59183f9164d4fd604793f38b3e07e29f8c4b707854fbe1d880c107d1457e02c838922bd4a0e3269282a5e315942b386e0a07f155c9784987930e308c4b983f9181d25de4c489769c9b05342674987930e0ffc1fa8c5c930f26641f889869c6f093c70b4e319c620ddc1ae8e369c6340fc1af8e4c98c701841a4499f933e0dac1af900e933f38e41a98e30931706640c8817c9313262c4c483f50802318a4c4c98b13120fcc4cf53ed8b460f124c5c3ff07fa0fc44c553eb8ada0d2a9f4c05d035525ee4bd897f07ea30ba4bdc3ff07e225ea9f3d3e707fe0ff44c053e792fe100462453e597ce0fd45ea4bb5976a0fd45d753e39202126448353df85ca442c41853dd824605f29e0c1bb017206aa9d2c45b08c23bc271ed3dd1c7a4f041b293a49c7b4f7471e8e2f06ba38ca9eed3df27824f749d253df9c7a38b29eed3c106ee40329ecc29f03bd4f4e7c5835f1ee54e969d29016a7830dac9e053cb86ae0da47b653c186e20d6481d53a586ee0d7c8084e3d9c7a39141ab8e349c7b0da41a98e3ca747183412148858a2202f40d54883910622142a2538d836206d447b53618fc21efa99fc9ab145a042c4f85327881e137c771520f8b7a02cc3be877b0e5a1eb440d920f01b149f62e78544a3531b443a348418dde21028b8c0b307f616f41ef515b8d921b4435b511b8de219ba6f5c1bb223d377e2de93949ba7124c41c92530a2d37260d98166996306dc1fc92ac82d306cc0b44c6d8bf208a260bc24d1a492b461ab91a8932709d40cb819f0af2264c60b8ad119c20024082911b18da05f42bc80091bbe059436e86cb0a222b545658dc50be60fdc56b4c6d8dba1b2c2888579277a36dc6f285f319623712568cc17271209d436e86cb0a2215e45688c6d19ba374c00493bd223636d46ec85f31b8632c61ea85e318a931b613a857908ce31b408280091ad24e8c66c4c6d8af209d4233850f0a22331488d8c4f18d635a463683f71a852b4613a85791b9210ec23384d50a1e065c0cf8cb115a205f4082800918d6144c66c4cb18876119c2878cb109b631aa6e4c4d52712065c0cf857919ba00240b28105223605f48ad8dc2997f136452a4c5b8bc60f542338c5a9963143c2868467087631a260bc579182e4b2a64dc46725ad305e60b899304ea33bc6588cbf1935334612e8240997f4ed488d854d007e0c343c286ff0f121f4413a83a122aa16146e185e31bb1326e13a89931962305c88d8cef0a9a00fc18687830f7634940739389193532c64c98d4e9937352423393dc982f305c9c48d8e982f) (ReplayFast.packedGroup 6 0x17ca8fcc1b507ea47e28c8c6e709c6186c33f91910a29470e05a91c2ab87440c3bb82e481531bb40dc83fd0151570631f863d0a8917a62de83fb0bd1477e0da91de8e5f06d405986ed0b7a0fec39755bf8c8256f619c911503420fb2addd08f21821c328efd1df01b156de2c795b6ab731a2c34386cf0946446c3169449067e4402ad8c6eb2b6156de2ca9100ab6b1bc435b55b386724a72ad8c1b7080614729c2d3851cb950aea158f16ab5f189c88d55ad890601841a640798c82123203bc079000201daad5c5bf01624912ad4c557213d569e29c853f086e00841a555a58ae21b82ad1c1c5041d568600d8023010548b69168290ab3f06d4175559d8a66427a907c1b50dda483c17547558b7e17a43aa8204822f171491d81170409566e3038430ab33020c029805907d9565e1fd8c12ab2b0d3402e8746ab27011418d55918b7a0fcc2f5558f8da21b142f95429826e4a0c8619421285156362c8858d2201045e3d687588223264c6ad4005822e0014088558b97322dbc4a1939917191c262b4838b0b31106617d83a90f4a1c2400984190e814e8637593a0ab130a6450855878dd61b9c5ff558589ca135c5565583967e2d142708a8e951b139454655818b06179aabfcfd306da3fc2a36c64728d9485e2e29216a07b193481e54218aea5082255c50709550f5e28583d6a65b09ac996524588024912923c2e3248d53cea799444a7d715bc9f5557d9f3a07a4786557ba1960c1a657ccaf061555e60f48f0eaaef00640108084aaeb15942ab8598aacf1d243bc5499a932430a81dd03b201a0d8480b503b86da0d5481d5079aace41e41f88c30aae7006c0118084aae30d541b68367207555be2b285d8aadb212c7da8457087a3ba2aabd55718ed55ae5f78aab09b62fb2ab4c451089e406aab3d079189151de0209476aacb15b41f093feaac7015ca915561812e13140ac4c45988a1e0aaafc3bb09f15476aaf951d1d5d557e22484611d49557600780a0aab700fc75141d980a20762a9bd5371c2155662b781deaa97552ca55555794d255562498a70a2bb16848ae87f0a3971bac8e585e896472c8c5945553961a210458f5551853245ec508554f9eaa38540f38f1296472c9c1fb8b22aa9b44b48a693f4aa6354c470a4b2196362c7c1fb8b20aa9720842f25543aa864782aa4c45b061d551e1f983fd16615516a498a44a9bb537460455439042536a991c09326455506220845320c53b8e22c8451087e3b8aa9fcf2d1e3611247914a8d89ae2a32a9ec1e71e2954ee0289134aa7339e40f58e62aa6f3e8c0f58f0eaa6b3e4c754844d1f4d54ce61c8c3707ee30aa783cf7f03d63c1aa98cf1303d63ea2a97cebd1d8e112475f517d81d2112c8be552d902e1d3aa94d5291c2637f40f48e02aa5354a40f681e71e2154aea4181deaa533c040f58f52aa4f15442a68fa8aa4b112c7ca55238ade43f2a90c56f041243f2a8fc03922453feea8f846108963feaa8fcfdd089a3f52a8ec44b1f31546e0068070aa332fbc1fb8be4aa2f205c2fb8622aa2b3d7c74e844d1ed1307660e8c0d07ee306a0b4c1b302d1544e1f98b30aa2323541fe88d6911b2294453889f233222329cfc6eb273d543e4208c26aa1b3d2ca85ce0b03ce3c22a84cff11f6207ac7105507aa02382aa82cfd31c420dc47f855039e5207ac77e55019f1653fe0f58f08a9fb3c842f18f28a9f7178c73854f98a923e72a7bc3e121fd3a06027804d1d0153d601f8461224552ee30994baa487167c0479243014553162a8905aa9535314a5454f38dd64e4aa78cbe317c20ff45e651d38dda474c8f154ef8aca43faa76c4db186953ae09f924ea95352a451954e98dbe1b74a73d2a30865529e36b856d28ea529aa72c1b91485538e0dc8886a9c306c44d654df9dc611247674dc98282136c6e454dd87ee3002a6dc6ed0bd1536607a811ea39f1bac8e754d783725356377851d29a743cc8ee54d18f9611c22f2c6ed0bc9533e3178670a99b18bc33954cb875a0fa2a64c82123c1531e0c881a101c15316a5481b113711a9e33f813f0d4d1cfe33e814109c212ca353c73f0d4d1dc691587712451530e4a083f1127d2f3e1fc8bcea983438495254bf808203cc08f54bd89b22ab2351c8290d4552ee0808436a97325ec4b754b7820a09b2a29c2bf28a552d62018be2a9670fc44c653e5a7ca25a2a58ce0f06be3dbaa57c59f21354e4636886d72721524ea579493148552be1fe83f314b952b636f86dd0dae0a440d5941d0dbe1b7407c943aa9571bb4174505381ee047a81bc56d069d394e756824d1e81390605e83e880cb02e40324e399c82394c1bb835d1c71394e729835f20853906720903706ca414aa54c1b9036626aa5c1cb8316fe13645be499f933e390480a8359206d2fd626f8bf4a94f15b41a354a18a5e5282a52cab309b62fe2a31d47328c5528e5f18be107ee2f6aa50c5310bb1527e2d183c0a7ef4fdc4945443925e0fc4495527f80ba0d2a112c22524fd47268e49442a93b26e408589fca937088c8775499826e51c41485497804e047a5e5c67d17952e1e26c8b86a92b015409c549387ee28eaa48c6d7026e524495282ff22ae07140e38290a92317442ea86d7060651c48ab81c505214dde9bb8394a91f072c13b548d8aca1662096c0b507e204b2a45c1b707f21472a44c4e301d9)) (q (ReplayFast.packedGroup 6 0x33ae6d683531b31334e05e83ec993b4b448dc8c9d1a060d7c23b8cf89987379c22d845f192336646878c69808a427a3fcc5070a1229b2203c5070a12101c3fc8a6d101b142c2848505075a31623fcc4070f73142452647b588c2112468194bf19651ec636b83e1091d101e20385b58a0e141453a44078f620eec6b28331080a101c2da880d097a12dc3da84610892340c6ea83010a0a23543db8c910a0644fc66d83010a0a23543db8c690ff20ce41c987b88ff3141446a8c910a061fe4603804106d632ca634c50527ce44bc603839319651ed66b28331080a101c2da880d0f691ec66b28331080a101c2da87b1101b12f425b83010a16140c28284f1075a236c6298c6508c2112430d8dd51922340c5c787b7101916d625e84b7080e0c0420283311aca142c28185050b6a0f1c27883ad1b3232346c688db18a6319422687b70c3633d45c7880d84be199c30a87e3a5e215123a9c017292d16d63d887531aca0cc420284b70f6a1f8c6c6844d19ea32346cc84bd080e0c0428185050776128c40487b70ff201046548c0706be16d46c24809aa2223323fcc3010f6e421c24785b587c216d23f1d1bb25f637542268d0e8f73531c2474753880e0cc43a987b1096e0c0428283392256068424786450c92221c2a24753897a0cc418c87b1191a140c2e587528f6f159c32285448f6b141461b4407880e0ecc1dc87b18a16141461744078a16141c2828c5d075e310a202c4051aca357c2038d2e8b5b084ca104405880a1ed43d88d5f06620e049878319078e16b41bb8ca28b5b178cb018d38880b16b46a987b50f620e046af85e31aca0cc428585050f720ddc20287b70fc657dc22f909f008a33aa3dcc7b50f620e041988d650f72117c987909f008a32723dccd651abe178c35095f70fc61fe22d6c7b50f6235946af84070bc6152c28485051b2a13ac3508d8d0b5a11dc6c487b906ee32a4205853b1a3a31a461f47b99aca58046af47b58f6235946af840706621ed41ae83771b0a4b4465647b59a6a357c2f1850b0a0a1ed23d8cd651abe178c2a5850b0a0a35341b984050f661ee4406880921c6161224fc6a10a3d101e2a583690936101c3d887b30df61e1466190c7060e44c44018449007a127a661c35d261531a61c485070a1211dc9b183ad18d13266021878e8f43342c22c8ddc8f37114422f8d06874f00f41d3879b0615127e66d8cc319a6326429d8cdf08170e2498343319aca0cc42ab849f081637b41ae83771b5e32f402c80431b71102e2ab8d5906a20d741bb8373081634a418a84eb1a7217dc2838509074a1e843e08423085211340718d53267633aa2d6c59d074a425c2d6440b86e60ddc1ae8351081634a62978ca31a6a35349838d468a6b0d1c9ff8cb708ee32ca205c5e306ee0d741a885370a6a14bc28385090bee0c542758d29078e32e46d4805927fe102c1d887c12be600c2694c3510635127e1988d65093e34a2b01c50b0a0a0e9420287b30f3958062f1850b0a0a1a8420287b3101a147aafec6f50c8219baaf9c0e308511ed698587930f6a1012664c0592be513be010811e893f14cc28585070a0a357c66485e3080a1ec43db86fb215e1f443f1930b074e34d469c849f2bfe0f1c6a984eb0d4213bcafb8d4702ca1144afe8cea893f14242828381093e3532affc505180d33de37d8cf6abeb010c1c29232a4ff0f8c93f4d299a520cc29b0c0450f4534a62ab8d589a47005c03f4331866234ba3f0c50b0a12032c0688ca9010e0e4c1c58d911b0a114419795f70fc21e4a68ec44508be363496d8cf48937142c28285e30809101e284850508aa0c1c3e7849a874f142c28383a6866335949b083311a3a328c3c287b30a16141420380d11991330e66d8cc319a64b6c66f4d1d8a8e200c6514d17874a37b2198cd6526c2345c02c80491abe142c2848d1d0f061bec1988d349a3b44c401e8cc89a2f357cafa8d170f0644c4019807e9a2f1eec68b84490845345eafa91871abe57d428585051a8e33ac86387850f66101466485db0eb6429c2978d1d27ea4b840fe82a70442480c16282ed1a2e43846948d23049e039c1388c6cabef141c28295f6abeb032c299850b0a121414afa845508c211246af84070f621ecc37d8785226200041988d3519d6351cafed2db1a9957d606585472be9108e28385090bee108aafac50b0a0a101cae58306a6c357d469744eb8a0e14242fb844509d64d8421155fbaaee047a275c5070a0a1a8422284eaabeb0d441b5836706a6357c6a695f5194557e60109166abeb57d469a55f78d4213aaafac52f260a11dc6a385070a1211242fb84230f821e248a28cc88f9b1eec3e643a58a16141c2ce83a4abe70e14042530b8a16142498543a781220e9a205c50b0a0a1edc20580cb010508a62ff8228abe316741d555ef806a01caaf6c383078e3902af5c6eb0a35045e05a8116a973100c1fd8b8ea2bb07048ae4c01a972301c1fc8c00abd3189c316927cabcf0b8432186e0ab571bb4ad555e180c65782af2c5910b1a1512af1c6410ce143160b290c4abc315d41a555df80de23eaaeec6490919576e1b18f32abb33a741268f30abaf183411f55d58c1e182c37055d3888a3d7aae8c4491f25573e22d84611d510c966018c2b064a30caae6c56b03c5572e3da8786ab93181430186e0ab8f1a3415b55c58b2e) (q (ReplayFast.packedGroup 6 0x101c2da832f084630846618ce309aa33d408285350662142428282ff06720cec47487e11d6220b456d818511c9108e66185350a121414211850a830b142428288e9030a333c3a38bc90dae49f4a3092768a17142c66184070a1214143d0450b998616d420383310a121414181850b198614d4284850508450cbe66185350b6a101c19885090a0a1e6c197842305fa1424282850b98d610ac4718ca2865f14242828407198614d4202879b1aca0cbc28583830f433744635450b8a1214141cd8423867231aa197c3510a1614241c28391253a36b46ea84230f7a1e4419787110aba480c6b6479b8a6a101c2028d650f361e841c88c7e8f37359419884070b6a330c3cd8c910a6a1014466899707060f9c1f486d703420304062911519860bf429a85b50662142428288e924fa10bc0188313187d265e6f084591a1d23363cd82fd0a12141402280f70f1e233467c8339067a23a401887e124f5233602288cc8f43359419884070b6a330c3cd8535080a14242828cbb19c646ec6568997087e37543d08cb2932f330c29a8407080a14242828de1196e1e861c195ed01a237444cb479b875a1e3c022879b0f4212dc65dccbb08b211346e64cbb9a0e10fc6814cad99b610fc66f4c9185fa330c29a85b5080e0cc428485050a7614f419d85d31946484c1f34c7f9bc210fc6ea4c5982a200c2610cc2108aa114421f8d95096e3632610cd910892116c6e684b71bb930466af8de0919b13cc8294535880e0cc42858505119a304429a8c93063e30841ad8375195930866d2835f196d14d6282850b119a304429a8407080a0cc42b48de11b520dd465d45358a0a142c4668c110a123164203853511d71904a3a4535869600549ff84070662103484f8c910a6a0dac6c848cd8b6a101c198850511d60c0c610842b18fe233493e8ca306861f842a283b90b4d328e93e83e707da0ee40d095dd0a8931fe47585b5184210ac1818407066231fc6498319213e0eb400d927d07cd324e6498d9106a63692649c35b06ce361263fc8eb0b6a30842158303066214141a18c7f075a0ee4646c8d50a8931fe203833118fe0c7c65183751a9931fe610834311d612042da8303066236a46498367192231fc3a380bd0b32323428190e2992736a4610834311d612042da8303080e0cc42818c931b220dac65b8c7f0e8e02f42cc90e38dea1b84ad087e098ff172ca464c218b6a101c284850518421ee41d68c7f21c636a42b493051951438e2848505184216d43dc83ad18fe101c202833121c637842b4922298ff14242828c7ea1c714242828c2106620d6c1ba90e3063e32b2871c4050662438c911d3510699438e2b48cbb863e32ea475c5b50a12141487188eb24270eb461f4ca9992236441b58cb699230dd41b38ca891d7142428290e30b6a10141988d6511d6134c0cd87470b9631aca468c9091d716d4284850521c623a447584050662359436887e107ce15a46488c6aa35306640d091a909a5438e2da84071ba2438c36b912f8da20f8495c848aa1c7438c2da81a10e8e0eb4895c50514a1438e2038dae9d63066c1f184d29ba3122424381a10dae0fb2174d22305d136e692682e89b5f19042454da9880e10146f083671b31357e22a8d989aa7072c7584d47875e151267accf51b1a11846814cf5889233d2648cdd5089211346484407880e16d269ac3e707d21b5c697c1a1091d34a61f383e90da2066c26947b58a1214143da8cf8880f101c2518d1d8a0a342e2848a6e99eb113467a48e599021ed62788c3e880f12942038d0b0662330c28287e305fe1ed44438c948f6b1414521833111ca330c6b28405080e342c3f186d1105a34a426985cb080234740c7911f00ce0c7c3da87091b3134a62e5850514f13476282890c9a170cc42038cc30a0a0c0c252847708560f9c72085cb24fa2334430840111e531fe1f38e410b96265c2008c7e99f30f9c1f486d124e1338e26584cd0da249e2667c1572425330e282850b14b932e6283850518e12396283850518e2142c2828c530662101c64e850511ca0f9c17f88e3192923962e586d10662101c64e8cb90a0a238c60d88e518ee49f4200842b186e2644269818f223e0c7c1e54cb98a16141c2828c5311c631c44728339192a4e44215927c993b14242828c6a992b0f9c3a384770686066c3f084d28fc74e441f347e18d1e1a4c2a244eb8b961d1a203c7e3080e10146b2850509d6379c3f08d9908b630da3f0c407080a13ac6f387e3066235942828c370f1e117c0228d0e89d71f8c19892fb0fc614142038d6509d61f8428585050fc630bc2838c430776235464e840706020cc46b2850308ee10b4262842b186e49f467c845b07da342c64a8ce3032602f4897926119711f8661b844908b63742275cccf1aca0cc418084070fc632742858505185e141c62183b91b2a23546cd86a109d6312c6c6868b22b61adc23b842b0de60fb42a280bd0aba4f9c3f0897e993b1ee43f1c5b5075a1f8c284850b14b11f8e66185b5075a0ecc20383311aca142c281850511b6199c6298c9d192a1f8c6e88449089a36548dc8d0a8fc70c043f14c9d8a1614142da83ad18a6128c6088cc30cce236c1d9830106623594281845b088a117c64e8c8d1b1a1f8e261842b0fc5330e2da83ad080e10141988d650946142c2828cc318a533e6230845f1b29) (ReplayFast.packedGroup 6 0x79c03a4589a2c21622697c1fd27e934a62c895c09a47575421b4d1d8ab218ca68bc6071a1f12dc21b4d0ba9824332683c5310a7e18ca54dc3f71535074e3ad81bf0bf2039c3fa86f903a631b2681c77d0f5a0fec2de80b3243a0f3267ac1112b9133ae287923c99cb18341224ce387f6550a66fc5f701d24baa66dc20721f9060e157824481b702f4a6385ec81ab03540c180da9987294465ed3bb149132ee65d845f08a63e8265dcfa708b23e6a65cc6e9028213849274cb78166565a659c1b50166471c8b84cad8a36494c25a4ca9a3c604fc94b4c9d993a299c10d890708060b244d982cb058a0aec53589f90e76287a651c3b3288d327610e8a68993314bc29d8632992f18bc33a4c958542190c33b4c938b7e1bacad884032725324625c8430991b3feca974c7f8a7214fc121948298d752ec9524c59871e497243ec87d10f600c2114c0ef045130fe36b9563051d30eea1e81aa814349b405040eb86d203aa611c5510a9a154c8374c21807a44c2075c0eb000530467eb8ff708963b025e4d283284240f25dcc2e1025e50ec5b0c64305192bce1388af295b706fc02692ba932f15842c348ef85be0b8412d823c91d323a477690290896417a474ced308ae110481048e5836a24321efc5c507bd20b65608c3b09ce30da404d24125c51fe60e0808f0df11f8e0df953a8faf007c69147c988062cc23dcd26f10051e86a1080c72bc1180e27381b3250116d6ad890f32955142e26e88388a0b137c93944238c82121a202c7d70f910e9617185d50dc10d0e0d991da865f15a41a342ff82aa31620c2ccc3080a0cbc47482ff1a3a0cc41d28505030a0eb46034185880a0cbc47482ff1a3a0cc428281850ab20f2c603432f880a0bfc3638d1d28e60cc41d283430d92141419784230a1620242a283b90e8e02f43d0450b8dea0bfa211c2ff074a1b241d687470dea02f4282840505fe347419884228a0f2b8c200891e8847290c53c84011219101617f865d03090e9617f87f906861b240c285070a0a23bc476865d0dea56fc6418c2311d210046218999017a126c6a38746868716d417f81850d8a1b2430383a5075a0d0a1d2c3e71d621d1a1a1c7b905fe061430386c90d8a1b1c18183391d621d1c1d6865d030a14d436686c90d8a140c28290bf080a301a181cd2f07d90bfe0c28505074a239417f86050c0e180c1818d35067232e48d48eb109161d1c2e58c1b18ee19842118583166d0c0e1d285070a0a20b463842ff91ca0e94282899705fe0c0c471850b24fa32541dc83ad0a8a19241a1849a8a1714141d289970a160eb461b450b830a156428283cb186d0c0e47283a5030a141418185590aaa23a492a8c1a860723944cb82ff074a140c28288e30a150bfe181830105fe1f8a285d27d065e328c3f0854507721d1c0d3850b0dc1265e1d28cb891d306142ac8555080920b61d6882c91cb0e9464e48cd86723742416ca4b074b14141d28d0a8f7f20fc3dec77f05d510a62b49304874b0e940d081a7017a10a40c285070a0614144cc87b51846100464185cb2b921ef433085f28f7b1ed43208185091610dc00c92270b96566465447b58c82128c88a47b3872a32641cd4429885244aa285c6cf09023ac21a1c0bd034e068428186e10a160bfc1a18339030a141446a87e10aaa17cc3d0d3e7180d142e24784c307cd10be40590d2885310a41d683e7074a069c28181852b921904370869306860bfc19c850b075a0f2a214c3a50342061428286d70ba6173c1f2848d091e0c0c30384a30cc2142c2178a42874b14142da83a506720fa41d68a50874b16d41d281850a0a1e8423b847d08521d1c1d68c070a6a19843d98d990be6366c2f18c488f67140c1b48dd5192e110c37084bd1bcd10a62da86d1074a1e8423b83e119c620b42e585cf05fe126c0c285050cc21ecc52183cb0a1610a453c47b391aa57a428047a1830a14141f483ad180e14d4330842e8f37098486645358ab20c62285c559213e006c2a2449b8ba60d0c1f6442f99d60da41ae8d848847061430386090bea108a214c1850c0e18242fa84230bc60da41bb8d9b25a632f2211c5070a1236ec6bc8dd501de10a43df879f1a2d0e962838505074a29d2202c49b1b220dcc6cc43a78602156484f83190036351a1d2c3a50e8e0fb41d68339074e1012203d5c90c0e10ba202c3ed06861d1c1dc83ad060206142818505080e108c2a28405085f180c0d1848a8847141446a44078602181c64643a7830a15642aa85f3074e101c6c88d9906e6178c5224407830a155424d95fe874f366c6f1843d089e375c25b8de8874b061428283a70ab215541d283ad07c2324c1ca8c06874f061421186070dae51cc2e785d3080e15121d2c1850ab215541d383a51b1236446cc83730bc6580a1d2c49b085e0e9469c449b86d20d9c6f0442f8f3a1ecc24d8d58874f06142aa85590a8e36f46cd8ded06d20e9c67244238dae44bc6e844078a0a221a202c7e10dc21d1c32283b90a890cc636486c72b790cbe29d853d0686328a0c2c5351986061419c8d1c830b06141818cc31aca101c2da832f084630841f58405182214d419885030a1214141cb8cf907ce0fa425d86d70dbe064c0d080c1222a1ed44748b61190249f430d842f173a4984a328b3d2382354c5dc41859aca101c2da832f084630846618d291aca))))) (q (q (q (ReplayFast.packedGroup 6 0x226e0d892928eaf0f4427983c48d8702f43a342738eb21d5c0c682730d8522568ee910b04091e7e3cf93229123538c43b486b827e104a42ec7ad242d214e14982e4909f079c786421990d6213c448885d0432226c1fc88528433519410c88a307ee22a242ec84f10d62174109885290bb2174427886b0422227a42ec891036e032c427886b28ca1bbc44e885d23ba535424888951145227610a88a89137519445148958ef6206c3be87ad0e5a13542de920f1a0643ec8b885eb00ce0c8c2bc839b11912246453884f90d6085442748658dea5712430c6f30be5213e427886110d6519446a88cf07ee235a430c86b0426008c0e2801b10c201fca8648638166477a430c29310d6213c01181c5003601fca83857904222224435946511aa233c9dd88b4909f21ac108884e90bf3cdc7a582491d45213e9ee886b28ca2194427886311ba23cc461889d07f2475c27288e6909f21949ee886b28ca22444308859109e2174272885e91234f74432886b28ca071444a88b7112223041fc85bd2676226c89993a10fda15e439594be9137139445d489590ca21aca3286ed2b3e22b444a889b09aa340a456d3dd10d6519445688db10ba139446c48ad8dda567c3be872d036a07141fd85bd21f653fc8e94865a7ba21aca3285430a6e00a42a082d1059a21941e283cd09aa05ec31988ad10c6237447988c307f2475a456c86b28ca071c458885d10b222b42019454916321aca3281c711b622c4a4c886090cb4f7416682d110d6519427988f510ca230446d88610dda340cacf48658a6e150c31994cf20ae219446294cd11bd415e271885d10b222b4201861b20ad533e45d885f11b2533668191dc90bb48448eb83f710b923d6435946510c6237447988c311ea0fe48eb84e311cd4f76109886a91db139c8eb45e58bca20849c748e1805a006c9ee489b90d6519444a889b113a0fdc8eb4899912e23b4a66889a912f238444c84d7112d238626d84e511c1533626f88e2a9834b441e554bfaa0243eaa4cc3fb28a9525ea9c8deea91f068410754738046006c03f4ce3836a338aa32c0c70bae568a41cc029005a008c00d887c880b101441c54618b7a0fdca6d442f885e4fd2988c1572621516e2e8820ea8af4aec33a8643054950f600e958d227d50ee11b82b6a7ff175ca4f52ef807e154c97753bb83720fdc2de9306a2cb007437a859722c94e5e328865d0dc148865cb84031285403636b86c90cdd3ed60c9819b064205f2777c63f0aed212e7da884b243a3bba716c6e924420b9a4cfc99f1c5a40341b383551c694e4e00e86910d2a57923f1c5630fc538ee71d836306ea40e271dce4306b638ea716d00d1c5a0d6c717500d86c60dd41b7900ca03f115421f901ea7231144227843b20454d3e26f84e909ca321299dc1b3036206bc4b45311838e1a5c15b530f89a61334345850096772cdc5458b1328962cea985d38d05c94c1e3769396a5f7123c25252eb86a63cca096c5c502594aee37a9310a26b18ec89a52b989ca44ea955d2a509494a86a63802ea2331bc4a6742fda9a64aaa017c643051d00ae3738518804b00e488c401d805e0094015801d05fa21f294bd39b00e144d62079456a15742ac9c1441d8c6e4b7a194c329083a44d2239c3f708e51f762df93a08e0b152c38287dca30706dc8c141438286469a351c6a30fd14a4614b948ea4f7110480f4ce38b7a338a8aac43b1d951f368aa846701de17fc3e684248f9f1f3c184501186e6404293cc6ed0bd549de3218672a4e706c40a08166a4e319f437486a48edb1db4958419f833e1b82936c64305154956a8b8810885f429c2175043a8be0d4c1b49042a4a707ac786524d8aa216bc8658802a233446403a523d8d9e1b1433952238de25332777ceef0896418290ec4912ad9484e0db80d6a39706dc948851a860306dc20191ca85fb0bf418083caa39f12943e2848e9e7b0a040f14b579f4e3cf41258f5088e716f48e744138216186c5ab412b8256104c23951dba0ba40942249068a38f172c1f350a1818e4282116c22d16c146a69e190e101fa0482897c6430516467ca41512b8c1e10c2879c597094657f2595cb2b164d438e2748ac48b87170c541506f89e20b4a835c019002e05cc0ac4a8d951a560a261c6e10986348a204d5cb0811417e3188674a05340a41474b2b950e512c59550298ae21934982502182a6026280ad01520aa118476c4ff78366136c8c74efb812e0f12776c3f117453b4eaec8f689227512c4894ec1867e1934a4c4eb18c0e18ca63dc9bb021627fa56bcad717e231dca258c7a9cb31b1430a4ded8de219da6f4ccbb1d4d379e25b84fa9bc718c42ad4b3396660fe45a14de19aa604048614ddd9ec23e442258ea69baf04c46d74dd58c0e10da6e6c6d70d9219da6ded5271ece15247b24dbb8c4e18b42a24dad88061cea64ac6f7192936a676a84511d9d36966d28eed08aa3bea6d2c45708c241aa6cdc03d061536668a2803d24dd36561a785390789364632182909b1b12dc27e4d89807e0c2a6c2c03d0a9a15848bc4a2d993a28b26bcce7902ca3aaa6b6c03f08ba39626b2c3f914bd357e2e59036862b0c6c18a83189ab30ff4a2287eb0f320ff495047e58ee61f926a9c64d28b5353625b94ba9a8f4d3c9704d398d2a0ada69ac04d1a69107e02782fb0df61be420f92de9a6b) (ReplayFast.packedGroup 6 0x10ec48e866127fa342248ec3dd0da6111c4ce93fd19891b4e1ee9389133a1b4c6c7845d12391b4e1ee9389133a1b4c48ed3fd1a091b4e1ee899d2712437c9698cb51b8633740d481970a1a059406880e1123e135c48e43dd8d961b4c26a86b7133a2b4c1ee93c495a714349a78ad309ae13745724ad38a1a4d3c57084e315bd0f764ce850d07ba2b4c56a43dd8a1a0f724cecbfd059a26725fec4d5275126761689387020a320462384dd133a31845d282c919ba00245fe8d7f18fa19b46e74c7d88a2198c6ed4bfd97fa0a6c5a24c47933a143453a499d9902143427184d7188e267416882c917f1311e287850d05a231f24cec2d11902135c681899d043e311a640c50d190229922e2c0b50b8a2252640cc8105a229aa640c4d914cd3186287850d190232142078c78933b14444ce84d709b2315c1fc8994933b1434288898f07f233f24c7c98f09c62672623c50d0a22311c2718c8707ee3182623c50d0a224f3c6284a4f949e311c6214a4da22e2932623cc4b09ba30da527ccbf149d2b265618c4b188613845624ac3988e2b2426c8ac2988f136c2738c46970f2e1c5c54c1799da305c6b35323a6461394a7653239586135c5605311809a013c13a52eb8a96359a970c6d70d92174c2e792d5a51a19ca3cdc2670f354ae624c8a50a567124495983f714d2124c6d78a70a567124452b84931b5e296263bc3f907f631da946c6310c520aa293ed421250549e607a8263024542ae96f81ed215549861278cdea37f092c8df92d68c8b19140988488970f2e1c5c4522f8d16509a90cc71b25c547e63208672a3e73bac83b8ecea3a31bac2f548a38dca228a8cdc4e1105d463e9758ed2a31b020c452509da60642bc84e4869810621a28c5c4f3029a42228abc5550c6544d603093e8a25316542c782a8a217051c0be5101873e481a858c59728ad421e062803090d719fc435482f8282469ca0b882ea10b50841f595e0a0af05040d98caca03f100c0db918c9b770feca174645890e4a0c3228240822700040068112884f03a42134d9185660b4a6a0cd0b2bc240f2694c6d70d9219c2681c49329ad300602292d480eb00dc03a48e18ada5692202c4052269007600e8dba9133007469447e1803a1f823dbc01d0f6d0bfe00e82fe828f00740a34897803a56da448c01d2b71222e00e958c910f0074ae04881803a486243cc01d2bd121de00e95e490e7007493e4871803a4aca117c01d045d21be00e915690cf00749304859803a462a421c01d22511d7600e91008c4700748584545803a4212292c01d210d00c600e8030855300742a24273a70a39f2115c8470d421c843928817102a188c29288428253099c6864083845609bc0418273025234341768293059e0afc43b8867110221cc445867f09d238b422c80ed110d04a613980830252071415482651d290aa601681c50036049474a4273810608ac13782cd1a1908ae09481c51e2608ac09482728457020c09488791a1a23940e281c71aa60bb4154885910aa06642a181c7005a071477f8e9501ce21bc11582d30d561ad48b384cf11323c3a115c1c5038e3bfc77e8543005a0a9c98892e108721d3c785875d045521be2a1853726552166094802d003621bc091885890df071478a81c7038a503a42cc1c51d292156016801b02450aa643c886e84e707147314185a25a49042d74083838e0714936808310e1034e1628220810704a40e28f0101060a5c14c80d3043621da069c855058a2162041c0cb112e020c0e294732a15020e09481c51cc6061410c80b1019604a416d81c70046071400d80d101a6224401e88e10aa23bf477f8dfd0b3e020c1a88d9b21361e0c3c390a7101e4b84869867f055216fc372827321ed23860e28f12912304a40e288e111223c4a470c1c51df922460948023038a006c2cf8dfd1e06020c1c2839106a23c1478885e30a92224244bc129038a3c02448c55f2612222690f858491070eb4361487f807656ea094c2190252072c43cc50910e121369e98e128a13071c0e2829f24d904a660082ed10ee30044448129109a0bb410c81fd0442221c1ff83f910f221fc0afc5cb10c904a660082ed043207f444482211a0607140e38d530526086416d85430a6e150429e889111ca190c1728129033206443bc877d0ec21cb44378883110e213428494d723ae125c058922f0922135443c818d2576057c30b886723a2095a444cd0318020bb4149889111ca0b943be87ef1a822224a6b8886911306440cc821f1112221c1fb919b10fe135443d83cd11c20eb444b4d419a0607140e38d530a8614dc2a0853d1106221c24988809a0734346004cf58c36138c3524cb389ce4e52600c219039630044384c919a2e0f42600c1c7038a49b24bdd5031bfd23d60f48f288eaf1d5c1e5422b8bfe08aa479c03d061123be68a8d5703d2349a473c5970c82128c8f9419f833a067a472c1c7038a364246fc1b325712376228901e91b716fc93c48d987f632ca46bcd1519e9101e28784068b6b06e42da48d592f63002467c1b52b55232605991f8918b128cadf412d892e04b2461c14f287508b614f822c918309ac8d9460f8c1e32420c1c0fd030522de0dc88e4916b18f4ad748b18dde561a456c0f511dd22a60c28d40817f00740fe8219017d229e0d9918e91471384946489fa7f64f2a44ec4592a81)) (q (ReplayFast.packedGroup 6 0x427c6b483c9001200ec0888351034a1c443cb87391b550f26287851119c2339c66b8cd919ba316c66a41a9859a13ea0cbc3dd1aaa06a46768411032e0f6414986cb0db219ca0d4cca5006e065c6a784ad07b20a4c0d2850f08da35242208dab0e6619e469a8c8114c5065e65283dd1aaa06a40cb85110bbe17041e493bd1a6e332c0708d3b277e350a2e0c1a51a6217046ad8bfd0cc234dc6b38359133a53d22efcca5034a33b430e85df1ab62ff433091b91a6e359c698899d08920d64a8f45df8af2041496543d987ba355436e81a90d96065c2888d2b07b2329466585df1a6219b41e493bd1ab634dc69d8d611a8603842f990b68bbf332c65283d91a56069433686651ab600246b38371133a1184a8f45c1834a34c42a6837122fa35249c493b51ace109c69243d99a9e0f64652443b82823fda1eccd2b0b82177c1ec843b0cc6165c9dc8dca88771b2c36c8d5b0cde264c21d89ce87b30f646b393890cc609a46a484411989177e36c86172576177c21f84590c3b35249c38cec8bbf4ee46a145c1895a28f428785899486140e2498a3e895b0d441bc836306ea356c63e8da088db1b2c36c93890ce5109e2a98d92884b0fe458843d9834a143c4fc89fd065b124c4fd42758bee0f620d2c24707ba35548d984ad13ce069462382751ace33b43368d5b25d60cb46a183a101d21134645899d06ba16246988ad10f061e243c287bb102e1bfc21384250c3a161423685028b130f746aa8511277a30341ea8d3a865b11341ee8d550352065c28885891a620e3c9de8ccb194a350c070832d1a7516261a883a101d21134645899d15a21e0c3c487850f76205c37f8427084a18742c2846d1a86140e372867d07ba140c2ef85e30ffd09d64f38c4705f612b428785111ace267469b827519da2ff46cb844d1ab6329497585890f0620d46988d6b070214bc6e04589874206fc56f44ad93ce12b46a785c111a6311c2c480491ace34dc652827519da10fc01b87951ab60e8497581eb06f2458a3cacc7d1a86165c9dc458991a6170425689e70a1e144469b8ca504ea33b48938d87069215746ad835125d607ac2c48c768b83353c4c289e7048e0f746aa8d67133a3524233843f0b821e543e0842501d246cc67645c19a9e12b46528363130a35242e08d25034a091c3888d111a311c6638c8710895b170412383dd1aaa12b45368d771a1203d40bd8cee94db305c25689e711a6311c689843f14d9305e12383dd1aaa46cc2568d0913ce14446238cc508ce500c67d44ad930a14446a48d4f095a500c60b84671a6d305e4c28d49088229b62878a62895b1b2c25689e7834a4e244f38a6d182e198c6ad83a11a9234c4225803f0a9a0c343c286ff1a8616142f18d6098ef10ec652931100e9305e4f383dd1aaa1ad40d286652712170412386dd0d96143c2ac86630c66356c30485f31ae635ec6ba8d770bc61104aab4a6d87ba355435a85c1048e29b42ac86330c123492536c1a50cca29b460b86631ab5305e1a8836d18ed29b60d286651a9d279e1ee8d55082206943318cc4930b10349c49387188d17062e081a5834a34aa2e0ca6d01ce041411181c307ba355428689e71ab6305c33293890d6a04446a78d490bfe11046588985194a10ec01b804d06f201d438a87350b82043a4c2cd372712352422082fb0742143c288898526c634c41a8803f0a9a0c343c18adf8fea2b7c6b04cb186c234124f3c1050446279a536c223034a234c6798cc513cf198c60b432d81a20cb2469c3dd1aaa091c8d941a59b9e234c0d28d5b03d204420d2c8d30cc2353c4699389034a373c640851103d2079c6ad8d49194a119ca018d36834b373c14b8293034a143c36c89e703920a3c50749e791a6185c6e7829b07ba3554287850d0a221ad45378a6d14b228bc539867d0dce1a9441e88370fde442465891c31212085c4f348d3848e376c6bf80f524c6234a640cd4908ce09d2469cddb1afe03d46e7824707ba355465281e702f60f746aa850d09f6049434d8033008a32049c38d491ace34c446984492349373e12383dd1aaa373c8d98dda9aff35fc6924dcf9b9e04443308dcf2712143c6a78d4904ea119c4e84dcf8526373c86f83dd1aaa376c35a824719da092469286090d961b648ab8676a1bf0f746aa8ddb0d6a4e24123850d0cc213ec662815b0492332c6a48d250076182431985591ac234c468f844b1039376e6b3824f19d9373e14986d9034a072414786cb1b9e376c33891b91b9e35fc9c382471a92359c6928d31250e11241538ccb1a3e1d346b04ddb85261b646e786cb0ce5373e1ee84111aa9364e12691a29b1f039c48f4d878a1e14446b64d7f8496359a6b6c569069d3416233871126324b5a681ca41148613645234cfd93920a6c5134cef8082047265fc2b705a532d62b58598995705946b64c85a78e0f12640c275194a0d646984c7d8a1e14441974c7799de143c2888d931b0e0de49b18caa8e23119c3884c619a32358469b8d31199635246a79145188b119c62247b981a21ee2623c50d0a1e305c9b68d4897fb143c2888387065d2b962cf90da933b17dc2fc899d1a912b7e2cf8d1e95a7143c2868d7b26da3762469c5f50bee234c6a4499da76a349248fd0c7007e4dea1eec3dd133a4eb248ecad507ee2b2a369cc7718a510ee0f58ca487bb0f744ce86d3088e) (q (ReplayFast.packedGroup 6 0x277c0968a2aa4bf467c338864303c949662d3864a913f1a5ca1142c7913e513c1638f72a4930f2c1e883b309f5491e0a781ab01f20ada09cc01f027149164219166a4430ec43a351bf98f629a28d2c0090699468e64081dca2f31b3c15882908d671ab4359516da88e10c28b5c6cf05620a328b1c29f251a19c28acc05b03c545067ab8f2f049a3a6a89ad135073144fe8068dcd251a0a9289ac39d094640da893c643053e4462892c6f10ffd445e36c81e2a1db0a04287479ba1021e6c8ce4645a1ce191286fc45d08c23e9a85fc45d187542ee61d8461230142e60818030a16f1a441544ceb99d6192415450b39d4e51ac7d0508da8a23b4c1b49454a0fb578c252503b87ba28b24cac91b12c62644a25899497b70fe45ed4ff789ae138c5fc498f931e135c26c89949fb300746944f3d8d2a0aa277ac2e311c2444a776c98307ee2642774c4a50de2578a76ac73322cd1ace359850e9d9705e40de4ec38a02379c1e54eb19d62117422f8fdc9d633f6423090089bcb116c7614ddb88ae1164229902e869723841a54dd99c423fc41b28fde8c97192c32382a89b9f16942874dcba12619d26e2c6530cbe143a6e1c5f9237d37067078f9d06e23d8209cc027027136e6288826c9b6f1ce40ba816f1afd36d6306907c9b671964335850e9b63184434c4dab88fa143a08ad3af0229369e44386708ebb15dc3ae4da38ae63cf26d0d30f09f1365e9f283f112c1364e36786c50ce1363ea1f8d8f1c0a0ddc7b24d8f86d20dac709442d885a13ea6c3d221173134be6978ea29aff04e40d54d7b910e188a6bbc54d22f135d6026856126bd35ce1ff8b749ae31b640f24471828e06aa0c3c67d00561fac3f387cb0faa11c40c384b29ad715647584d69920e23ec08588f69acf45649944d619ce23c8401d93289ab7066c0d081029aab4f0c11f8d4f825e00ba6a4c6f10eba1ada6a1c6d50b4d34ee3f084c69a6f14942474d3185fe133a697c24f1f1d34ae407849e9a4b14942444d238db61b343394d1f892e272268cd3290ff21c6a689d4c3128d33763068240978706fc7844b9199ba2e441f98eec972333745c883fd171d132626484c6978317bca4644c78b4a0f120cfc4c7033d25664ac8bc107f22f0a58dc3b30b4d249e49383f91635329614c81cb19492f3e5e7895c9a23344463283f5134134461ff94b29a131f842684cfb8a9e1a8492a849e814b1f840524cf385be4e4c2874cef88ce03a42fb931b0e2133b61ea95ba99cf0bfc1da809899cb3e240b28e7099c339a47a881651d3533765c08b7b07ee2dfa66cc7330061335ea2183f507fe2cc266ac0970785333681d945e999721c40704cc586d64472652c1f32ace41c2645c0bf041d320602f805b035531f61fb890c98ef040430993788f7300e43dc4c618a96423262dd03d086931560138122988f128c92447c180821f021d0c2e305c20e8468a4c3b9876311c774845b1d95311e22184451da930eea6f8ef4982f097c8d946038cfe180a606c0b30b7a49125fec3c1077e16942674bb98356051c3e04baf8c82128c33b4adf8c9a04dca148de1006221c40a981aa8013002489a4ad38012497a470c00911c12b46004943c94db00249cb4a3f8012575a261c009098527ee0048d2293cf002461d499d801249624c9c009217526160048ce4874b00241d248d580122ee2469c00929cd219e00493a290870024aea4835801257223ffc0092bcd1f0600490b88f2f00249e0479580124bc23c2c009227d1836004860c8e73002494d473380124a8a37fc00910cd1b8600492468dbb00248a0420d8012083236cc00922d51b2e00491248c470024421461d801242fa305c00921d9170600486228a230024859450f80121b820d5c009035514360d88db9232d13b60d895c31135029600495d501490f765198493145d06964438672832f002489a834a822314ec305920305210026288819702220c146a181a5199600f400494031ac233b469b938709da0d4c1ee913118c21e0c90290a71a5e347a276c1a5199600240cb850f072612921eec1a50222187421e8d4e834b0694286811107ba112c01f85c106121e0c853840d0a22065c2769403060a347c6308d6119964fd40fe9204834b06946b3450d8cc213b21eec1a522da359a0d2c1a507ba1b2c56943dd8a1e14341ee81a5199a1b2e08885c1084d0696088855303490f7668f81110aa6170401f8461061a1e3439283dd1aaa14342cf808f2792426a276c111007e356c2768787101e04442a68d431a3e35842efc5e321a506962e081a522f91706088803f1a86065c0d2850f0a1a14441a8835306d20d9c9b18da71ab619846d98461218e363c3c68d710e724db49a38da2895b00f4891446d8396045a088c46d1a6204440cb86cb0db24b24337446d9a624f6c0cb441981da2c42208c21f11a90f6610f893e879314ec299859887432ebc0e58b5282c7158c3fa41119a620f746aa9389032e144496993cd0086156484f832125920d446ad81111ad20e840df83c9001200ec0b183d91b4e37946db8dc500a216742a485e301220f5420c8c5482c7065c03381631b6a370c6ec8c2d07aa4f543c943d9832e0f746aa92c927124b4c9e680430ab20c846ad8d6907920024287844107b236846d885e32aad0f660cb83dd1aaa4b249c492d3279a010c2ac83211ab6) (ReplayFast.packedGroup 6 0x283a613cbd701da309a9e3d55514f12afe27284e3157d312601e93c6985f3d9c7a08fad084e3ab24bfc97f185e0fec6244a5989260fdc52c557ba1be271aab8cdb31dde334c69d556d8d9e1b1433755679d860f42aa0c4b707a11f8e2fc80e7011e167c3f154dda9ba301aa80c4bd074a376aa69c44320c1437e91b89d4825b48dc09648278e3e209a7efc9cf1fbe28b2818c02f1b7754044e54b33986e25f42018c3895c736a4ae790df1d5d2b3e567892107f22b8a498c53b08711f264988b33126236ec3e4502d90e60fb2657cb291252100c5934c4d807a32ba5f1d03108be40b2563cac717c63124a258c4ca98744f436c5175803245d28c2cea7007639d23f8c7f121324c0a679c6f519e51ee61b587b88bbf15242ef5057889a461267ac4db20ad1b9e3738cf4a8530e2ca6941118c260442977c0b701c1493623092ee9f931bb47e44891912e224240ec03d1039475630894c2a1eb06cc87a4cd18c1233428aec3fb23a90916308824488530e2c214504b896e0f1c29883c3004e14cc21b46d983921b62820c5730a1d2b6e01b8ada99bf167c926452b889a337a20fc52b083d3b06760928281d71534075502585f245727e4c5832b212f863269428845f51ec1174bdb92be2f6c5f04fbb9f9241047dd90510126412a766d0cd03b651c26edcec30a02185492482a89b533b346ed8da89d9b4094815845f1d993afe75f8ebd08823f528c9c86923253afe21e84571d7d34be6978f4aa4c349841e54183830609b29dcd3b91f0d54eea0a8bb2aa5f54bc51955398932140aa97c9fd053627529c2c28d28f61512144d385038a0a2285fca51253e03b45145023888e42fc811551f8c2650e48704881a8f62202a8bc3631fa1544691b85170fce1e9c4ef923b1455542e4f98295140d541607e81aaaa07423c92090d4a5ab163437a889925a954065148299141153fe95c8a4a9fbf0a64506435b86b63f4c1aa8fdea9db1bd433854e783620ba637482e8905f29ec4dc8a7514ee20ba1d0c3a1163d538e292848aa32721649af5181893228b25d5cb0d169a072c5d550bba30242ec8c98c3aa9bf1ccc4fd51919496286c8c889f48d471b9c351851aa9b719046f654d584464ac2a69d205207a10a2675cceb0a1d533e44586caa99b1734aac54c59e660d5476954c3856208faa5fc097077d52f664090fca9670ac412c8866a963020c00e44718376037403d807d08e1046608c811b0061494e70792531f3952660dd80e0a6ab4d5486940eb807a03aa56fc2e115bd51ce09c883aa8d7171c2e4913ea8cf345469381e719415196a04836b28bf0d7c7ac54578aa255ec2d7511da23a3872a27c0412bf50d6e1b3835b1fa1511e2e385c9251a34a2a21d2b5086a227aa1fc1c903be1b6668a86d8a87b4b241e8543ba6fe18b48b2542fa84215a4a33834ca84717cc89093eca81f1bd42f7865719e549f693e8d52a8171f843c253fd812e00c29fdc12321114fa62a58d74846708cc11c82a4a7bb0d9470553db85fe1332954d5852ad52a2e9548a8aa7ab066404c8544814300f405088f2a7a7227c27d4cd5886a212a122c2b501fa0912627c56100212ece1708545006206ac07e829096b70bfc66a4b49897a1a6255cc4e7157104b6513812d146509de3ba91090ef21d8c5ad82771766470c5a44b5b96b6470c62753cf9cae4222998c54d266216129e6ca6514ce136453553cb966e03b458953c981da299a991cc3717ba293407650438a22047a6bfc6dd1afd409e5ee94d7186d40460e591c2988713942718a90958b4c8c6218c3709be2b12807c4db180d333666690112086403c1ae9026a02355c41ad9010802315340088306a78f00fc72e4cc9808633227ffc3671ffd3c0e0f48f02a78b1734ab14b2b96562c3a9e0c4fb07a14efe16f81aa9f9b19bc1338dcc832f002489a81969f971b3436f85f29d733ae47e6845f1f954ef6a8293bd06ee0dac7ed52ed8d8e4bb29dece1d06d238a2992c67125a619da44ac0b5112935d60f58d749e0f3c1c7045261878a411e25f83d09cb70ddc7034e4786ba0d7c7094e3f9c8e396c82383771c7d396e1ae835f1cb5461601b9260985b4ef47b68f8706c6382a204c409226108a68c282288127168404983d5264a30b2822d3510e61395672a904506ea38fa72ac35b1ca94ef6a58837506b6381a94dd29b06b60d9c7ac53b9a8163d72325c2e10552192c3069482a76b2e240768b6a8fc70bdc3f153af8bf23e3a9d6ca27246e290a5b4cb7f22f62da29d4cb2729ae2c3a9d1cb6b29ae2e229cbd5e1068e318c95753959f3a07b4707431d83be0774297831ca727301c8eb8bcc830f13640c343df942229744f483df14dd4e2661b884117b932e65238a27135a32e4520538783421d1a9c2c64b0519404e80d90131d91347e4ea8d1f13a14dee3258290923f118448f53798902143a9afc5a705511a561d785a68d231a543489128a68f2c2c33f8b44a657269c08589daa637154ca628fac9e7b0adc3488f3ca63327a491d8a5ca62305045df40a5814a143a987cc8323362fea978c6d70d9219ca85bc5692bb9182e16f850f0c1642da975c6db0346123272ac35f1ca94b2e34882b6a5474a8c70e83671c414a8e1b783751fa549663679258a5373d841a98f6ea50f221c33742b385661304835526389ce52f2096ca05145e)))) (q (q (ReplayFast.packedGroup 6 0x1a6246cc3cb20260f420aac0110712016406e80df00fa055415288d9026e430c47281ab0e660bfcaa248d98426016400880dd01be23640aa82a5014201f4329838b07123324a108291033204bc9fd8199043e0b44160942110d257ec9ea894109ee0eec25e8b289283194c32f8b39202647ac81b8dcf0d32371246cc21302aa0a9403e80df01ba0044329838b07120164a1088d9038e09ecaec95fa91b350843e082a50cbe194c6648293052204bc46c83d1269221ec9ea8b39128256ac470801c92830b4c44f95f3158a443c8f98f630896417246cc6b50a874f4c169415584ce00461c58389199201649bf8155054a190c00891870442150c16088d9067204dc86190e10522081c65283d112fe266a46cc38b07124dfc00882210a860b0402c9187201a055415286431992236413f8279040e32941e889411b5211746d2897d133751544fa497d8bc6294a4a0c9f91666515246cc22122ea523c14882430a76444c107454380b200441c5838926fe08848c3900d2ada055415287ff0dc644943218cc90526019c169854304f2227c56f83392186103446c9455159a266a46ccacf11b213541e88ac291b325044be88d9108202cc5b64adf85a6227c1038575037a21a42ad88d31bb6212c1e895f2959f2a845cf8b7523362e922a1c22107160e246648067041e51fc05580c70ab60c8c2a190c31d82169c6f392492c0e25fcab48f8893372b3c4d1899b15be0fe49874adf98be466c5f4499b9336466c4b54acd920a0fec2018c65159a2f9c8cd8c5c92fb250446c91df16ea407c5bb48d9927a21044a3454399aa2362008c07d01be03741c4838b2ada40340aa82a5224a190c66480590526084ca108adf12fa2b5c16980110143071c13d8470802301f406f80dd0c860a44097898b0022212c76a910d0a864f52008c6430522262c26a819902b601f406f80dd01964dfc1a8918d264657ec8f5808b26ee15745cc8ed328a202840084b99a4de2e6256bd47f055f09ec15781aa92fb037c0aa807d01ba2672050c97d01423d9c7ae85e31ec905561c4838b201a4dfc664805906460a4c14f908102aa461c11082cf059a083c05581a1018e2b5c9c48ec315c54e26110820f018e332476183d12c0d4bf697e952d27e92b5e9bf8067109636bc46cca4b15ae0f4426a8907203e2fbc46c8c5290fb3eb47c785e31f55055603e80df01ba0e241c5956d1992156c9bf805905260b3c1328259059a53ec320833f067205540d58483109618548c682a92492581a0aac1991b5e1cccab38ec310fa05545628ae3271153ee66480dd01be0b34132838907160b3c03e80cb053e4dfc02c8351052658246bf873310962b5c937cdbd29fa25f404794fb24de3d924bec97d1cf153f6a7e8f2aac13099414996091096559c761910f1bd158268c695f305fe4f0263ec027027235fc41d8097079631f4af95607905a4e22aecc0272bb206aa9c4d5332711443e5268a5098df31e48878c6eac0b1bac3728c7895af4f1c56b54fb92fa49bc7ae85e31ecd49be624926f060d25f6a7d8e7a90c7218c615897d07f630e2809c3b5075a404ab01d13d11c158062eb9036aad355a480a44b1828212c2affc33b075e0aa2aa0d0c3297655041e54d6591fe0fe45154ca582f205cc0d548e38a0220b47cd48bb85fe134a459c90508063592452c219117622944718ca5116557f6149802f1fbd57ee3218bb2abef1f8426755f3905a4c8a92cc9d513ae0fdc4e6466f8db61b343374c898dae4962633c243290e219a4d1c9a319120fe463355059b46480cab1913d0a1d42ee07c9504a0471b6c3668676987742ec61d845f204557b6321866eaaaf555c4ea55e993860a544e355e78db61b34338542ba8563cb2af2c2af02e60b4aaabd55713495316a6290b2aaaf27044e2873b13b14f1e9e395569f07076c7774f359d423e0c1268f34ab8357044fa55d98522054c9e155d796720ef2aeac6ab0c65537e5ee8b251872300c61b829b29fe02a29f8d3f10a7e343a9dfc19f29bd03f607e80f9277e08fa1e1cb390785573e72682d290c725f461c8bdd18561bb443155cb85360a5c502541b8b4616943654be38de219c222ed41b08ba2f8aae4ca2b146a0fdc51955c5803a13eaae1c501086a133aaaac67525e25552ae0c29b145156fe3198dcfa90e20d259cc5a31b9d2ca681b8dc493033354859497f930225fa58ecb1d16720ff459b4b1996322ca41fe8b26aa8b37546d74a5f898e4fb43ff43f1aa8a524c52f83f114f156f6ab18cd2a9bb21cc669422b88be08aaa5ccb9701da2dbaa19c5a30b4a36ca886c4b70865359e2cf8d66a0270e546ca9377097a2382618d51d20252606886898107f230c283cd07929b92506a1994b912820fdc4a34aff95fa2be41fb8afeab73300c61b8bdd015230e267eccfd13e54d5e9d29356ab6f2e345cb83f7173156be9b193050ba61b0a1d2c3a5281a0832ad5c6ab2ad95696354956cab471ffc88b55a18c5a188a56fcadf038e354a63ec433109524164878c7d1209567e7518f8f29ea3d72accd4150549565e3ff82a4a74b0a6c516506d9206294c2018a5088bb506c9d2845d20d9564614c8a14877f527c1e083bf0d263712ac6d167109508be321822eab0f14e42988598ab07506461e88808a07290c2818a3caaab0e2c6694a0fa07636fcac482990926) (ReplayFast.packedGroup 6 0x53e06e80df00fa26741cf807b043e0b4c238910b09e604bc2a284d5078e4f1c886903b243a4e3c3be877310fa4fbc0a783f7108121f65e3920718e109de13b882d856e230c9fe44cd8bc630ba13bc6912ad904e6016807d043e004416782cd027209dc2518641084621a4a3184cd1b1a3e6c7c38cc3077629da266c2770022128c03e813900f2108c16682cf005a379c7cd8a77076a1494198c083111909de16682cf057e0a7c1328259005a037c06e8011066209dc66985cf0dae1b4430a8451071e05b4266883920591336a6593c088a31b2436b8fcd072244a4425918c84ef037406f802d053e0afc166833104ee114433586592866575ca3983c088a3037406f802d053e0afc166833104ee04e410f8cc31f0d0cc639995611afd09de09c82cd2952084c132802d073e087c1498277071e0e4c1e884d5066254747ae8f5f08a229e474e844d10f9114607688d886634f24451951117dd09de09c82cd059e084c14f8265005a01f403d821f002225f413b92c9078e55b47cd8de90662133c53b4331a31a0bfc53b427781be03741498067072a31f442585790b2a163c36588a51a7504e616682cf053e0994123802d00fa00441a88067092204e4320842300f209dc66983310b9e174c7e68579072216542288d8d09222b8c45282a90bea20b47b18ea929ea3e9a228d3ef099909de00884910272108c16682cf04260a7c132802d073e09dc4178d8d1f12114494f846c905f087c6614277843e00b4109849112fa004409c80df01ba108c399840d0c820b3416782bf04ca01f41498de709861b8c13b8f8908a24634a3183b514ed114622984511dbd11b659b8bb716be11b4629427789220e7c4349463076a09dc53c851311b23e9c5348459144a14344dd4277a9525724172877d0ee620bc1fb8a61136247c452d414f978a481c628413989220b34167829f04ca096403e807b01be0374008829310d204e466985cf0dae1b243688fcd22520e4430a8c7d19b104e64348491059a52a414f8213059e0994016839f00fa01ec06f80dd043e0a4c4be814f04ee06ac6bf81390e662ff426a8cc314520b94420877d0f5a4c6213bc2ff297d053e434802d01be037410f8011052609dc52c81ab1afe04e4399894109220e7c1ca956d078e133c0a74a5990d21244016839f00fa01ec06f80dd043e0044149809709920bfc01886cb0e660e541e3814fa78e40ec75186ed05ce22743be8773029e29dc420497d8dae1b24a778fcc84ef21a4016807d00f6037c06e821f00220a4c4be8199027252543998277128316542c78d3b0d9509de24883952ada0f1c26793c71b7e40ec37682e704ee29644a0427784ee28340e589e492fb12441cf82930356025c26482ff00621b2c3998395078e4f1c81d92b30dda0b9c3be8773029e250677189b9269e3e9a0a7c9b318f247c4638402d81ba00441f4802d054a21a40a748f189464a0a0a7c64300fa01ec06f80dd043e084c9ea814f177211c40d582ff1282446c1c7816d094653044784941a40a225c36594872959053e03e807b01be03749ea847103560b4c0a79021006100b6166802c91b328ac1fb8a3491475464a0f483b9f223a9c2268fa0805b037403e883b0332026401684cd90d21492016c83b03320a7c13280dd0022037c6bf802d0e6623644a084cd00fa0d445258c3b071e1e3c451852f22dd2506167850091b30f2c1e692c9071e0c44806956d0b4e134c94386f109f520ee008883b1137128c03c483b853e20ec10992be9077004406e807b00fa037c0d5889b04ca20ec1a8883905fe00c43998a4b09f2228c1c78c3a9077037406f81ab1076037403d807d1136099406f88d9071e23c652584f911a630ea46cc01100f601f444d8351059e13f4451cac5221e3eea44dc3cd059e13ec43482fe8fcb27f41fb89f68d2f4ebc79b43bf8a7245bca2d4253aa7e54747ae8f5901263d6a0b5cf8508923e3a0aad3c72a9640ea008c29300ce016466483890716004432f81550fae45d48c3816b05820b349e182a504a60ce45f081372186354c0fe920103c2081c65283d1077e25fc7c389fb10c6129c18b844f08a63b2218bcfc70fe24122129c38b0022197c0aa816b059a0a948ba82c127860e2402c91870ca633244a082212c02371441a913926ee0fac59c88d92692292c474910f1f0e25f47ce416b82aa00440b58267054a45d430b838b0712430c3038253062e56ac31694911b890c5e32f90c30c0e099c32982d3086e227c874869704f2082c0de8ad684a70a941c48cc9052649f41119541149627d40f982530ec21de49858a2883e7042c4d7416b8022099c152805902aa461c8ba87d70cbe194c30b8cc9071636f41c48293128208840fe96011b8a20d433d95ab1b2252cc169913921d234e488993770872083c1f581c904fe0e7c8de81ab09aa06b40f987e511d2228c7c3816b267e3b5c21e8ec882d74c2c716877d0e7a1dcc56783170216226c0b58edd0afa2d0218bcae124a22b720b5c10b113605ac75b8ebb1dae23c418b48a395862ddc5b98a9716f24cfc45141f3959a1f9447481f3267e28d42f18f9d1dca10f476841f380ce4c2c71687790efa1d2439e8acf0bc607cc548889b16812b3e573889b190d1f96516930b1c5a1df456c87e518e92b364f88ac39c5a28024a0cd5f0be523661e888d92b4a)) (q (ReplayFast.packedGroup 6 0x12921e0c3d109ea462c4468ca5026e1294469884b147a27e48468429298904b6167801107820b34a278087043e0a4c096925d0a020f7ca7f95b9158e40541fe8a5087bf2b8c601412d8022021c1e0829f059a513c109821f283255cc149812d07be33241e883cb2ace135427d839f075a212c1f8846d108228b21efc6410846518c0219566825b021c10980df01ba55dca0c8d7f057e05640968cc9208e56ba096d4a9289e021c06e821f2aee5064a65812d278e40ec6df82e50ef6206c28185831f920f7c964831f0a66459c2288a5687bf4924930412d88ba0fc409683de88bb0fc49d643c184ca0b3c1e082cd0cda124400882930a024974043821f158e56e451c8b2b0b0611721e0c011078233241e583d12aca36cc25e81a88783196400880870426037c06e821f2aee5064ab983c100860c7c018852f0a6214cc02a86dd08e20fa41d6843725f511c62ec8db309920f3415f84c10d310f063368011010e084c14f92bf01be0374abb94192ae60a4c6f183cb07a250ccab883c128ee05c437f43c187a20f2c1e083ad03510f061e884d50922506401682c7148603ac1dfc0ed17a10eee7328277987656e2129c40f2335076e5c18b6882ab190c09b92a50356547c9df95630521028626b84e3184900b63ab9566802300b400880a1043e21a433286630ca6197c1ca80430ab201fc2f9916528d61824a0a40bf879a13ec31586a926bd028601680110cca198c1ca85590ca6028403e807b01be037413382a510d2076c5d980bf27de1e3a05fc02d0cbe194c05080bf04ce0a94149886900fa037406f81db00f62eccaec93d5167209ec00888f10cca198c1ca85590b82373c2ae8eef0b6e0e5401393490ab201f41a88067024618cc19082d10d3652a41298dbf02aa3e24751845319ca26ca0aad3c7207652ac3bc874902aa178c0fa415582aa3e947898f411d5a3e5c7ba84531961094e7c38f9d1f3e53e428f41db84ce197c03d80df01ba5484ad1827f0d5611c46c881aa817f084c050c02d0022088433286630ca60e54021855900fe028431486092b31028603f805722ea02fc43483c0805b00441a88293005a028415288f103b61bd42cb90b1071e05b443485f310b2171c9e285b7240244843eb948104a61d74a1183d10eae41ba129c845079627d4525825328aa3d7421a951c84a7292c25d8bdb116e0b94481877501624f7c884820304a610d479980931e69076e016822103b64b2413b41db814200b442283bb0022088494e82a511e21f5c434829300ce0e542ca858f0cd2218ca0d83bf14be34ec89483d10eae13c40ed87ff29020b4a431c3cb221e25fc80a8862877700440168221253a028415286430fae21a41c7866b02da21141dd9433077e297c1e8875709e2076c25e8ecb05a61ffc1058ad6877712441e58a4b13ea25fc75181f305a20b04528919114a909de8ba827683b7015c10481db0fc2568a050c0a1048e00b43eb886900220d442518641084643cca3182210082010c94e8259059e0b34ab383ba905b287c9038a648ebb17cc890949e89f3359451944cd887e1164752445188a241942208ef888a310fc22c8ee4878321bc10740a1859e0f04050829308a112ee5aa893888a3165c166937f092242fa1e0c011005a088494e80a107820e3c4bf910f1f0d0f06008802d0142088494e825906a2099412383ba877f0f04298943328361eca1ddc97f077d02861678259014103aea8e9514814300b405083bb0b2e03ac1e843bf8d2e567a1ddd17504420f44964827780860e3c03f80bf201a015c107414f9346053c4d083fb18c9053e1fb8403131904e62498a72814321a400880a10dea165c09c83950cb20b34ac785f30ab617246ed41398b2e03ae1c7937e814300440168265053e21a411082bf059a4a740de80a100860f2c075816d0cd61964a8093c081d70f2c1ca93c10b2a163c32b84bd1bb502868ba87d700fe02fc5698057077e056410792610976130436b838f0c2a1142016c01102720a94478821f01ba037c03d807d005a04e415288690c86004407580a1071e0e4c0b6899d28662d6c0d5827f04f615141dd827705a2053cada83bda2b61d720a7c14f09f109de13b910b05a50eee44f882d077a1b44669427789ee053e1dd8cc3133502860758213043e037406f807b00fa00b409c82a510d2190c050911b05a216542c78897240a188cada95fb2abe43fa050c0dd01be01ec03e802d02720a94149886904ee03ac16980a1029e133488590b309aa4ed2266c139054a21a406e80df00f601f4016827705a611c40978122829f443c075c21f01ba037c03d807d005a04e4152829310d2190c0088351133a053c248838f072619ac6de83d109aa03ac34d922f0d66234ca9095fb012e4fbc0d5821304f643fc266855d28aa5144617851f8bc6161490f851e81d7053c1c783d102720e4c24880dd01be0a94075888d84f657940d540eb87a2150c1e884d501ba037c03e899d043e032c1a8829302b613cc46984cd1da65154a2880eb04e51336a5c89ff2a3a3d742668f64829f087c06e80df00f601f40168139054a21a4321801104ee053c378911b245e2ce42ca858f112e44a4311952129d257ec30a8213004e4fbc633414f81ba037c03e899d00f60a4c169814f014211c488590b3025e13541e394b9221a212a13bc2af04ed) (q (ReplayFast.packedGroup 6 0x85405f861f00ba508420392a3139101762c688690c82017444c44078bb6543488e836728ce16342c885ef0be221a43398785106a1f844a09177087a3d3205fc5970bde17c410e821510d2101c2ab858d213e005400c848115b224e42cb84070aae427c00a801909022b6410a91ff0b1a17bc2f8821d10d22b743e78d1f1a9602fc1ef9277159d02fe29f858d0bde17c44348adf0ce61e143f082cd167202fa56fc64f0c86514a3e7c07903461f3a56ed467077e1f3c61685028f9f14fc2c685f110d2190403c94490f9e2ce40cc8d08890316342f785f110d20d3456e8731090219043a388770ce6069c41a4ad995b217c42f78597080e08542ab909f002a47fc56f858d10d23d3c6df864100f219cc0d183de95b321a496a8597080e08542ab909f002a47fc56f8019139230b4240c58d0bde2b646a1848095bf087c1df950d1cd2380c1ba80d127c625d23e7c6410846512425c8784890316342f78ad900ba1cc42408747034236ba02ec34d065e01741d78746880f165c2f785f1043a085443485910b1a0f2c20387cf12734b543258ad68f9f169456c87ff0f9d101e2f885ef0b2e0f2c2c6859110d224e44e4899f15b2226496a88770ce60f7c2038d1f1a952b661d783b3068e569c475493995b224e256ec58d10d20d343988641075e19cc2038876927316342c885ef0be2085443485db28ce0f7c91e86730ffe22640ef859b12712b662ed82150be217bc1e5858d10d24b542cd85a50ffe077c49cc93928ce0efc88e861d0f612b5e28f8acfabd24b12566d595065d24e61df911d2a1a0d9c49c4ac7888a33ea0c2c59f03091ede15487b71086121a561c3f9172d2a46064851094e734b46b78d8119be329a0acc02102b112ee13584bb0c39296e51b959113b1296636c94bc890b121476a48e9abc223a2505cb0116260a5457d4a079b9a43aa493c927163d27be367863d2325278696a86f50b22163444c83df0ce5268e2b491a49337143c3ca85d8931b467477a945a93030fb406291fe92fb1ec475e84591fb92506aa789390b3e3c6249cd54f28ae44721dfc3bf1e9d23a681e834718c615c4147488d8bae223246cc641069922969ca8f4e9147383c1b28f6e911b031c10744818bde17c443489fb0902502a0acc01f02b23202277c01509dd1f3e4cf8eb2893b1f3c24e4863a9062062427ce11108b079c78747b188aa115c763466f98b64bca315c8f109811896a1083968c3f0114ad445c18626011a2c4c49514cd148631285210c3d15ce27189ce8a3f572c4f8829913dd13de64091fe89eb47fc0108c7e89930fdc50544c1a10250b403c43df8cb6193c1ef44bb8c0a1aa48ab448988da47d2238c9f313920a5c503446da186420424384890ae650b222ec36f06aa387a1efc623106a455a09acbc903ba50840ef81352bb90efe4278e0e877742ec121427790e60f9a134c3bf183507fe94e82208023004417082a504ce004417082a5059a09dc065801103fe352c3378d3f259234b41b3826883ff087c0658011052619b41dd8cc9071e07fc69f8d5706ba34ca0ffcd1505c20b8c5d594e105c234541718bab05ca1dd488489c913c2281c5228d1b03fe43da1ddcd2d04d2355c18fc3691a7d09de36f86cd0db60b8c043822125760e4c2f942699a5a09a42a98d6284d334b46638c4d1a35097683b825d08a6455212ed07724f647ca096d2b52b9d04461e883cb097a131a008c011010e037c06e9577283255cc0888653025a09740208269188254ec152425d8222004496e80112aee021c06e80df022204b4332865f0ca6198c109821f2ae60a4c12e82a524fa09dc18f83bb0d563714887887920f23e1a1ddc011054a49f4043821f05260b4c1dd814d211213548878f8729e203b452843bba82a541427b898b05210c7e04382772aee084c93e9349282a0f4426a86b505a6462c1578ccd147a23a42c48087043e3e1c61385e31f390abeb01834c84ef021c109927d043e0b0444f846f07a227d48878ac529be07cc775425d84ce0442096c25d19a20abc9e141118022021c06f80dd2aee5064ab9812d02221f040b786fe82db2ffc26c8bf682ab2f645ea84d917a5044609682a50c8600440438213043e55dc18f8111058605545f0911b079210a48b38243109611b20aac1110022021c10986f1025a0a94321831f02da037c06e821f052612441ef815508ee03acadc4111825a0a9400880870426037c06e83bb04ee430c09b8be1022250e40d5427780220eec09682a50c860c7c0b6829304ee443caf9898113e909de0088087077604b41528643063e05b406f80dd043e0a4c22e9089029a443c469827688bb0a94008808701be0374446910f216627d21ddc011025a0a94321831f02da021c10980df01ba087c14984910cd60f7c09b8155035611dc1dd43c181d627e218fc08701be0374abb94192ae6010c18f8031187a54ec299941d0db905b609682a50c86004404380df01ba087cabb83d107960f040b6845d09e2446c1e484372186212c21482c3048611b651e94c513f111761e8956709f6430c42584bf075a28f40d5936313f209eca62416d8022021c1e583d1025a0a94321821301be0374a0c95730cd605b422e84f114be129424d813702aa188c20587b088bb004404380dd01be04b415283c107960f441ef8137035612fc27d43df8022) (ReplayFast.packedGroup 6 0xca20cbc6df032d35563048d5483a709340e94e498c86458a719d29b277138be766903c9c4b1b44a594e198b7216ec3fa4b9b97362e5a369d1730da63bb2704cd39067b0cf46a14c65833206846324df39cc23a4c2268e8e9bd3023c971914d03f11b4e20186d28f9354a43e44de581da27f26edcb130519191e29d86472905090636382408a4700f42914dc1836e24f26d4c97f1a5d3696022839c867f0cfc2434d919c920c9c6f94b81a2264674107495f840e0a420a4c14901312526a5a895e8ba71d1c1f485d3069924fe4a4893f1701363641595db216533661f5942119b1361643987469b0750d40be4d81a8a251541bb882a9afb3a8c01d8e709aef3a8c7c2844d1f1d35ce7759069089a41724c8c98f1321349607b8d249adf1904a314d6582ea05bc36e408180320202611cc231ed2152c7b24d519aa20594674427d84fa0ac42874d4381820fb24a4cd4312920ffc5d14d4388020ff44a34d3b85be08f25e2c2ff178934e601880c12441310e16982df18852a365468a8a9a57056487e4c438356364428749a184b208cc169499998862a2a4c8c991134213744cc44b9908612e267dc039007e37da502ca05183d33ae0b884ee99b30fa41f380c52a45335e46e81230a8a03d4148485da8420a421b6cdc102ee21741b683791c5d21760bb901706de391240fc85d103d24164828a5d07f629e2668c3e1073132c64ec89d309b22752060c0c1210d329e9f3907b1811321e364857695db16fc2de8aec98ff086c1524c7d8482122a49fc93f08062dfa62acf3f1dfe07ac700417786ea0d9c1b98e3282e305dc0b881aa91bb005c62a44b9a2ee12e49bc88dc98eb38240688e6e98cb02642924c6381a2328215ac1ab056a0eea62fc4770f9d3066345912a97cf530c87e444397ce110c60c48dd908645a222dc45b11b93066ae98f6897cf3e9cae88f6297372e6c26c8b9488b74e4460c845b17cd30669c894d320552e8626b84e317412a2e5458b36940b136460c48dda3b62374817843d20c510165028a17146210145174245a65e091262dc0152a4509160ef91a3048a1b62625c0ff2ac130f670b8fab03d63c52221c45b08863e62617d1c50021309e1518010984b024478f4c15807a39c2120c6cf0dae1b6c67540fd81fa09025fed29d210222325f3c44520392426201849312112f6e20189fc97b337bc0f68e7895f72bec2d74bcf83da3e8a5e2c7e109a52c9e2f78cf2964b2aec1fc8ab6961f13a45474639a4ae18e2543cb0f164e2a1c8cc8b24977325b4273891697334a7c8718c4a96db2db4a2f8e0496db0d4c1b58e06925303d443345c38c1249b2270caab17da13845f944c388f2130a015c5c312522e6401586f516d92ece6b9893c9757008406490ba9733087456b48d98c7e23625c1d50b144d2db6936802f0c8640f4099812f0cee19c49e182b10ffe172c89a84a49667451c3194b2ba2ce32324a0c6ab14d924a60158941043a4ef44944a7390d2171c2e48fd893df30544bc83f9185124be50b82991405200e31f89ee8b8700ac1d0c869288e43aa17ac6f510d233cc433402b8b2e01745af8215043a017433085971282176c0158ad705ea34546968d7d1b02329c6c1855106d6200c1d08bab0f0e34ac07642f5843a00ac56b859705ea28e459989ca85eb17bc434805d0caa087401589410cc22b5c37a859707a20f2c26a91b3167221dc4218c8d27962ccc134402b843a17bc434805d0caa33cc4a085db059e24bc5398a5b043a176c1238a731a5a0bd468a81bf28ce275416694a9005613541e88dba8057176c8bd85c3005529ce6968d7d194e0dac539492f8bde0174167821d0b2e2504166892f1b762cac5998a3896bf40f4252492f8b2221a42c686f50caa143c3f086232781244e492892f122624ca5adceb11d7a37947634b558b3e4992599d50d198a380a580cbcf17a9249e66b892695f7432c1854929aa5224a4a188b32925354a410f85db15f62c044944b41a2f6271a599c21f0bb62bec5808b29924a03b44974b1383424f52580cb131602034470e8d851c312c066f88e8300722c0473f4b139c5203447454b018ac23a2c6bb8e8295f754247f88fd31f6236147424ae781d22b6a2e1c5c316092b860d7890c95bf06dc0d988f695bb3d1c78c8f4b1e02024c7a449418922250256cca271466125c5174acf842a1bd46e6914b0ffe50fa4f0c2152841250602e8a06927349b456b44cd899a3d5a44ccc8d14951f3e421843089033cc41258f6888bb385c1258e00880f0064a29426388ba545c70e40bf802a0d3202ec597043a085402e85910b1a0c6413180bf080e12044cf9421069a018481844818b2e017451c4407979236ea131c215043a165c02e8591063216342f785f110d21204a1082630f9e0b84321864b11d20a3c59c938684c7165c02e859106324a8c51c40bf9fae38947f6836b147101762cb85ef0be2087410a80bf0c3e1634203889900ba267c7598cfd0c86520c131867280bb187c434942100ba33cc33993e124da509475948999a9617bc43485db1fae38948008fed0aa200e41b591310f0e203c2d7859b13c1101e10a821d0be2165c05f861f0bde21a4240942100ba101c679867327c249b43e7ceb31fbe12643dbc9d52b1228ca240c99f0a0601e40d1858d0b2217bc2f888690f9e1eda203c5ef0b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e1768010805303ec184835b00520f04a1e808b087a037c06e85950b1e0c1c01383b7012e44a444395c5035635fc27d88d30d66225c30a827b25e10c1e06f830906b60f0403d802900fa0d44a1e808b087a144496480dd27da0f1426380310d9618742cd88d50e6642ec8e084fb0d36212c06583071da61f047aa8c49213503ee1ad943d011610f407d40298a8200a41e240fb80f2108c07d8d170c824a0c27d86b3059e343497843c1843e2a2a1add43d06b60f0425b842287834b241e5435ba5920f2c10d83b306b610f4184821f042655bc30e848501be004421e80dd287a12fc0d584b7076a0d6c278808b0a220c24964821f1e9e212c1e08fdf038e151403e8f871c663072242c21f06120ecc06f82132ade50f404594a9002210f425f86dd096e0ed41ad84f10a224b2406e93c71b7e40ec30e91e10106212c3bd881b078242ec018807d0a063f2452b43c184da32fa1add43d259212f41e5408b8436144421e83092592037c06e8011059a022c10992048117462c10f821305a20b041e88ca51f76022c1dd893907760f04242835a87830eeca2488d306b7212c1ad408b912a462c0ad821f0a7614fc1e4863d0eae0d4404583c11e8a148c73443c195ae40f4a4188d319aa0f043e0c21f26ae34ba21ec51125920b7496080110f820b3421e47c185ba00441708880887b352c69681a30db6348c911826107a23b0c21e95fd06b5144696487c10a220b7400888f308e2348a479c041072655dc08f435b86b638cc7a78f471cd23c047a68c4511e50d6e7eb8fcf1f5e3f447ea835b1a09144606f80dd0a221f04020811f859a047a545d4192b0e0f12183c89515160c1c3c1878d0f121bec3ad87bb0e4a205c6db8f311e163c347828c9b1dfd3cc68da8f391e4639cc7a68271000e4ca26dbcfa11e2a3ddc3888f9895173d147b48f611e623d7c5458f588f834b2406f80dd1b6e1f046e8c17b07a136de16e82e12586220656b8d2688e323041e84309a592037c06e83d3253a0fb4a6593ef240a1b5c36f85650b9e11c41a8839300fa01ec5af8881204240ac18487c1258e37446db502b90d24a32184c3091d0721a401843098dae220436f87332056304474d8f01061200ec01f8e8286133d1418487830df60ccc7a35021872655525afc21b002111c661780dd07da087ca4685550d921b5c94e92050ce62d7c2384d37a2f627f2511c9b914f61db45114c3f968a2c2c547876d8eda47f2238cc3f008203741f6821f291a15541e4957728a603741f6821f291a155461f804125920f24abb80df01fa0f447208d0f1a6e40842388c8d147934de1e88e411a1e0fb436486d70ce6124426a8d372057086c56b4d37991a086ca5c4c3fa59203741f683d1043e52342aa83c92aee14f436f929d27de390406f808500aa1b746878ceb1a6e30bc61f818301fa086c56b8b2b13f228f4810d18f1a5d407ea6488da9043236c41091dca03b29440dc8a289b87087c1f84d378c8234da545c4671b8526664cc8a8a9c971ccc68b40c1833603026face4b064e37d280bc28103bd368e6408da2962f2c5c0768b429f9b228c7e68e1280e701cc8b093829cb31b1c72c4d718a1e0a046b85013a20a4a4a53aca7509da299a807c5bf2a853fc602695ee9fbb3f648f34bf5ab0a2fd27ecc56d29ed35d62f18d749f9b0d8c7b94fc78c82446a23dc47b1da90ef635b917f0779075e2b081d69f77455c32d8dce970b2e245c28b6ba3ae2daa7d8ccd504d93afe27d8ce70a01304675f8c109f073e742f18f9e9eb719d46f686329e6b20aca2881eb282230f276ec8e10699394e6a992af069d10661fb8418975b54dc59141d385ee074a5b1cb6305360a5c5d64c73812257c2635c59f1db9314621a826c8a7b14f429b859897e331ac8664b5d97e22fba4dece531f59225698d905a89c326f4953934f16ba31cc6288c7109c216fc44a4f0f95ea45ec57e4ef98ab231a25f8cbe507ee2fc277ad4a129192f3e5e78f509ddb13944534eebaa623b96a4b8d6712f53b7e10490ec97eb2fd45574b7796ee45ec5d1452d8a5a043a76ec54f26e132161b692d9133d30166968d4b06de328255ad393156a403c60244c5825a3bea07fc0ff012e13146424ed78a963ea42a78faa8a97152c2a48fac8457153c11548a391460de41b08e069a77078c6454103916e34ea060c1a102060302312d2050c493b4645b8d3b14653b364b3896909b225b2765d26329493b1e391912c8c8b4a0c3224ebd89b23fdc5f64ebb836a241a69dc1b711fd337669d8cdc9247248c57c83f915f93ade49e80ed128d2b0e5c68ac3128504760b7811c9abf1b5c6a982910266357a212c0ed0849340600a802106792c3e9c689aa933326645878b44887b115c21e8d009d63319403c4e938b9a548a747c629225139fe21e8ea4990f1b1c6434147828e42e25e5c67f179539be86194689b8337045ba4e6583be556489e904097174a7c52845778a1e15dc3f04b8597122e142718b8a978b2f1427d4d6d9ada0e5a730c441139d148e2918d9a9ab707a47c544d18da213420f6cf4b1c1607b47c54bcf979e38425d0c20f1ab6322a19dc33b20592a463a98a91023d2e6e5cd8ba1174a13745cf4e4987024112712c5091c912db65b6940884bb124412e45d58baa3e0a117c29f045d19263628e24867f192419f432985f6) (ReplayFast.packedGroup 6 0x4767818f4481e703cc08e452584be1e8a03dcb5f00f505261e38f9a80f705247aa807b029200a41a88f4b1e323c047a985e30a92177c2b0888889c3167c86e90d2887b17e40e181cf0e861d7c63643c188ca10d210bc5e31ea901f68d68f5280f7086c03e8213240614bc0e2807b01be037495f88d5006210f419d86432842548496081c9029200a410f83c1042e3d6c3d982cd19ce3afc2708f50842f00a4960807b01be548410992bf0c86480c1e0807d0a5e071406e88d500625084478843d0676085c0a4821f071e3d2c29282cd133a326459595b68a4b3afc1e88b8b1ea10f0688c8ded07822f8a21ec53b0426480a10bc21300fa071403d80df01ba4afc46a8031284223c4901852f0a760cec3218247042e5484960814900523d6c8b38123071e091c014852f0a763d6c24881c501ba087c1e0925f191a2f8c69786e314962d7417394c107a2339c3be839f09aa3afc3b9917b058221f210bc07b2a424b040e48029042e1bdc901925f1996235c29789410c650f064a08c988293086c0a4433f84be0a2a0a4c86902910bfe10f95c882931f04166833f005205243e080df00fa01ec06e829320460b3c27d82ff035614046e6907f09aa452c75f80310a4a08bc7ef9247141e0b3c52d8293295219d430b821f1afe203219fc14900521f04149902301be084c03e80dd059a410c19f839507a2508421e957d150d0cfe03e8149052600a43e08dcd01ba33241f680df00f60b3416790232296084c19f873311aa375c69881dd043e0f04abe880da4b23e1a1e0c2931b7e29dc1e0433f80fa052414980290f82417c3c783cd073e373406e8cc907da01ec16694a90cea18a41678213043e00c415f83b5076e10dc44382a9067e19dc64386e3039213847cd903b05d61df43b9882d1f26110475447c18526052406f807d00f6037456b88d500621f04091910b052600a46e68b050cea15648a58ad7224a0b4c0a98b328f830a4c01481492296373456b807d00f6037c06e88d5224a084c32186750062366c1608ebe8293037c03e807b01ba00a42488389071e128c4068b0509aa0a4c56b88d50062048c32182131ada3afc1608149221a366c69483ed01d60a4c3e08d9f9a6e2dba6cdcc992786520a6b6c6b517c52c161e881a2901b128c1c783890922037c109807d00f60a4c06e8029059e0afc1668de31ada13542808ebf09f60f2c018822f076620340ee8a5b160a0aa494682352bce36e2582d4a90526087c6438eef1b4e16dc30b8d7f13aa275c8bd86eb25022c1435e94789aff24bcaa8867f250228ca6b6c29307a236ec118902d105e2e2c7c442318462191a691c6cf0d8e1b6480b4d0b8dee0a8493b4d058bee367a665d14b1b9a568a3d1c0f5038e332c0ba87a2923f093c48f4cd58aae0e0c6344c9b80520e2c9194c8186de34d2622c04f06b257ba60ec21100212dc63218be296c70a7c5b04a8b81a244b49cd95ee824f00a40934a0b806e03449a087210e3a1cd433c951b0219161e2a48587243e434a4cdd0e11aa523ce64095cc91d340f4a108d0a91c7476489b48998aa2148a06bced101ad22165b18a0a91032dd45b28dc116e6374c5b84839842a47fa19bc6fb066d02fe18c831b0a5e02fa3d8c55719691bfe850888d0bae36ac8fa447b88f606aa242cd930d6d10a647492a488174b8c920937287833d44abc8fa286b7459c22d411b8236011a1a2c34508ae39fa1a2cf5f08823a72187d0e7256a4a2a13ac2fb04e90ace3d9831884f7072468a81c52b4104c610f8086822b17e4073811481fb35b41ce40fb82220f2c87f850e805300a41c58c2f01fa03ec014838b280610a41a280850082087c3848555079255dc964821b28a62b5c13d8f4f02623d1213dc21f00520e2c964821b01f61c242aa940308520d141e49577010a0104a298ad701fa15a4205889882631ec4a7f8c0281fb03ec014838b280610a41a28085008200cc10f87090aaa151c1e495772592037c06e827b026247e437b945315ae03f47a78f450f620c3c3c488171eae3cbc74d824d259909ee16e9453110104c6014838b0ad211fc96483cb2aca0f44a018429068a021406f89930566221207dc029042650a2014c0290782443c04583c101f6091c014883901be09ec06e821f25d601e4098864503320d6c2aa8511205a1214a0c90790dfe217a242c65b0c8209ec9758029107212121adc27b06b6022c014821f25e23d2c6698cc287830d6c13d92c90196022c8008fed1d123f5c7f08551007a0d4c1e040fb805227d40458029107209ec1ad80dd0af2019c2a0821f1e962c8c10d901d01f6528a2a0d2e107d90f066cd878d0e4a4ca47e0435b878200a413d835b221e0a4c94191f90dee36ea1adc0290a82190c1ad454184264814149827b078200a496486730de21bdc6dd81a317920a2c166825f1f62238a1e0c213078114463038423221d121613d807d22522ce4758443d852636ec5e4910e8783193c01492050526086c6dd81a304c20a2a1adc21b1b750c26a3d828b0c120aa2183cb39133503ee07d82e484f700a410d8213072615e451c821f14a228a44f18a5307fa20820d1d5c1139500a618480290726198433381a325920f2c91783c0834700a410f83930caa561ca0c83092592044401684a5091e068c4c982131de900a69648029079503ee3bc874903e9)) (q (ReplayFast.packedGroup 6 0x9451f49fb804a27ea4f3c02513cd2676012899c932700944c94985804a2612469c02511a5219e0128866908700944214835804a20d23cbc0250f2d1e5601287948f0b00943c2460d804a183239cc0250e711b7601286dc8d9700943654623804a188a30ec0250c39143e012850e835700940d54a6f8412558a2c4c5030b1229ba631c40329ad31161bc943686bb0d746ec447b804a11ea580cc451b2e2c02622cb0107fe4f925f1c4e7036648ac88292309797459c012948710852eae0128c67004e2eaa504d4212a46334a183c0250cce0c1a064c025266603244ce4411882241e217ac0250bde0bd214ac9f5052a28225a7cd2f25ce217a587c15b149607cc4fa4a0f8ff248624c0c0252b7d253eaff8d8491df115422b8eae906f172c94e89808f1f013c5f146df807a2f2a36dc5570ad20e0c2cc46cd8aae1e3a353c20923fd0d9633f86e906ca0a4c1744365a57a1a9c41b81050ed65354136431f8b962b348e342db85aa0b6c5a7419d80f6531a0cac10b1381009636686df032a4d4c012819d0db606543669324833b0c7c012819d25ba35746638025063e3be4650932106c92146048859d24e90d960ca8d570a92328468a8d3f18c60ddc6ba42e381361be20ceca0f198e358c0ca8d571a2a32846ae8d3f006a178c1b24195833a441c0ca42e1878e4bda0d3c2f901224f5a0cac19d032a34fa0ced2c9004906560d386df05c21d1c0128557063e34540ca819d18d24bdc6638c631942346c6749075078e013497a817d1aa2214468c42e1804a155c18f8d1505c20b8c964909f198e318c6508015009a1cc4699835f126e253c0e58a8b1a350c7e01286df0d9a0c7c1c1838526a50c7e36f80250d9a0c7c477838d26a523be18f839b0b2e4d3218fc02507223f2c03d936685bf4cec58742dd878e36d2012c2df1aae009416e831f0022328218fc2df11de34b4663803d1a2a1584696831f180b153493340259a5a0b7c99e8d571a2a07ac1b8804d00492bee10f802b0b2e021a507c2dd00211ee6073810c86ab099468642df85c20d543dc82df1a1a519a3dccd2d180a331c01e82e305ba00a402081270442326c71985db1a36357425dc59f15f50d56602936b1a42331c696824704d609946b185f906aa519c16f43558082049c64d8d4b06aa34ca16fcc051a5a331c6318ca11a360b7c04785530f7234fa16fc03d1a2a0b7c6508d1b1ac6013404793290cc64f8438d871d1a4e348433c8a0f097631146a28d4b1a66181c96d4c059a5a31246028eb126ce176c6968ce91a3635742cf92650cc237e2602cd2d1892301401493670bb633a468d8d5d1ac63afe2cf846124c930166028ebe98c7318c69f4ebf9a2a0724015934c980b34b41708d0d04b219b46028d6319d2109c6904eb18052441a27bd31309ed218e2b588628813071442c85cd0c8e533210bcf451e9639a47588369007a032c7aa821708120f4c6bc4eb180523d4a748d4212b793a2612f94349883015c620807b230d39fe44a838d1dad397e37a92009cb7182468e4e478482538a296cefb0799043e026810f06f201d2087d1611c8d002e087807100160034296809e821f1c5438987350e3e55740874e49947201bc4814e4783d6318227fc4a709fd320622c8037190110f6073843c9c5313ec1e64c8d94d2295c51693bb14cd2276646889d08be111c8304df99a5a115c6a544ad8aa2162a03fc07b00fd0d961bb8b2680e70d94027807286ab11541aa84ac82c70bdc0b14df3a84247fc1cc4de39d4600dc70542058b7e08126eec29f005d36d6825878f002e00649f84da384c24f0a640c0e70bf24ec2309c10104f2184c94748ad915a36d2507c2fb141d1b562a890d4897700e4640433d8db6368a011c02306790ad636a82b483a3074425d4ddb8aae392206dc07b01b5336e02d8cda95c306cc5704dd380f65262324c6d50c9115b603d92ee865700a4043432986560ca20cbc56d032d0f7e2aa83de89eb13d440c4dc1a8f6376a66bc85519ad130e261924495f7154457d433d802a0cf215ac61105692b362b48acc8c57128c31544f985fe13e26dcc67d09b212ba6dbc01d2b692dee15483b323250f665bf8b7b17220fe41ec484d909a36dc7238e5a9b6f4f747b6435d86ba3f8c1af8e2886bb0d741bb8e1e9b5737cc6d58eaf088e3a426d5c44508be397a6d3c4451bf13676a9a8d9b9b363abc2238f989b37111422f8ea49aff068c8938dba968735fca89821f168535fe10f83fd1b3935e603d8dc293a713541e68ac884a727444e789d313b2269412989c69adb0a8c1104d13948624042018a4486eb0dd41b98e1299cf167438695bb215e100486740d7836e486c06b4bd597aa100c5eb4c838dee088262ecf8b0a9a3d72369c6a10815053e369814f09c613744c88c5d07f6320a646c89d1ae5321e026855106e207ac0124be3a52e44b25e5c55126a92e2610e801096f3013c98a92de96d70344a004b339d8a00ec7454b2781a24fa2582cd791f450fd668983f507fe2e3a559c19b032605f254bc1a1051a4562507c1c32671235e8ce828a91ab1bd433948898d9e1b5c536487d90fa2de41688a9690fb0b3c16682c51565162e01e858a905b191421a4005800a46849664345868a3772406cbcb1c591f065b58b888f47435404892e48ebf195459347339932467a371c1e91e09) (q (ReplayFast.packedGroup 6 0x4be418a8e0d06ee3e525a4d0571f090b661588b4885ab0b6416a82d7174d226694184c090133cdc7ae8f8f249a3a8a3cfce851f7a3fcc7e9808f11311e4e40490d28e230d8c38843d59ed60f543cf879290df194c60f86270c5a21ba643c021048530d63278b391db930ce01e80391bdd235e7018e371bed10ce21989ac8d9f43341a7857111ad11e68269055089a3b62203c5ef0be221a4149858d0b22101c67982cd042a1b3c23c8b718bde21a467985f1147e353c17a46cf8526087410a948315ad101e10f8597010e16442f882930d9e190c31e864f043a085456b943f0056427c30f84068d5f2dc456b4405880a28b2354c6a90d5e143a614c4e31495306e4458992958337944f8445388a6117c80147c1886a40f4873467183d23c52219c10b13e50836219936d0f9e008409795230521043e0f5810e83b3158c0ec41e58a76181410681e48243133c0908c990fc1014e029805519d51936336802a855b1f9c3f6876b0e564adc156464ba39247422a9c9db13fa27fc41089f089d73aa41278fa68987349c42544ab819611ec05144958846181ca244195934a06544e7447983be13d4325446b8ce2364c321943e874f156484f8019002a21a442c858d0c3a193c39892d9074e1f8421b832488d34b7433a44299d4e11847d0414982923d821fac3ed034212321ecc86928ea538c1d88325a8ea122c0d084ea833f21a408094710b8e067a12ecc2922a5067e2618d4513f6342423c819e847f11142238eae83e70fd41ec41c78aa6552205acf590c120984161824301f20084214823f016a3e8c36b9521051e022c331839c816b10a43048261286a1ad435886ab038e0b443168f5f0ffe16dc42c887310de07cc32681212186529c16182cb27c2090c77f8019213e097416d89e5079e30ac24a8c03158230d41928c33187202d41f981b1206a40cc81c846908d61bb4255464d820243844168fdd086d07ce35a86ab04c20b4404486b10c5a3d7c3ff8609038e21bc43982c30596090c8d48eff003200845e09577079a427c782841103e510a63048c1b0d621ad43e0862d038e3d7c35584a50c9a307c4378873026e087c1308665005e10a46a086d9020234fc21b47c18cc2306c03d86b51ebe182413081c70586090c8d48019004e008435a86b10d561ffc43c8f03226a0f3484941f3a04e2b143e081f31bf63bcc7678ef1190e3ad269fd0ff23cd306e332860904c20b0c1218c1b1a7e0b4416581bc9f5f03447a54c1b8d62064c30482610586090c07c8f5f286a1aac7d186d718360a3a7d1c6b11ebe1aac3ff4f5f84c20b0c9734eff84c21ad43588609048646a477f4f5984c21ad430481c70586090c11f91a90032009c8498f0307992c9659289189e8f190c5684f318aaa1e542cc4f058db243f2781c6b10d561ffc43c8a5e9dff009c52f4ef5a11656c2777c86910b13b8e849801926913b860fe821910dd22a64549478985322a4906418d91520632385c8a90e15208e45488228ff722a43fd4c1f8d621aac2874c1b841a296255fcfef200e178c8024abb9b26346a55ccab918522aec2748c1a95732afc55c8c1e9dbf09e4a1f4edd8aaa20d41544ed58ad223ac1974ec591c20aa2758d0c125fd1b5638690970da90ad636782b50519026672b80989ccb2d8456b4ccd91ce443a56cc2c9044110ae10d842b059a068a215c42b052601ec56c86432b06010c01483d1059a333481e84a51d6255f2666c07b19fa0a4c3219583008603740148ca5026e47d42528ccc885710ac10d8ad9859a147a215c21b1cca084ca108293059a190c56c8ec516c206840ce842a9d8b0a4c7328213059a190c56c8deb058206ec76283bb11a2336c9e781ed0a5e3d6c26a84912a5e45ec17f4ec5837614ec66d80e095b306ec10f856b09ee218c66d94351ba60f22215c42b2a5e33f41498bc915b22292758d52f15b233f223dc08f184910ae0dd84a517e24a94215814d08f5399614992a095b312646e28ad8892f125c5314e4f843e28d410f82991425392e10486ca97bf563c8724bdda9d25174219449597ba2f3424a8bde9c67172c46248d5879218f446a4df98b2e22d4a1d4dd980b2350a6e7c21313c9371614d89f89ae701ec2e0489d9ae622747718eae9b6b08e479e42ab827e0aaa6d9c1651349369e7278eaf1b4e37ea6b9c89d1ae63abc2228ee09b2f09e48ea4d5b9ab63d2a6c2c8891cd1047608e8f649ab7356c7844d7b9f5207a478948899cf207a47314025804a22226bac025289935c601290429acb00946b240fb804a03ea665c025199523ce01288f28dff009437f4d63804a3b726aec0251c95355e0128d709aa3009476f427d804a09f2548c025152115de01285769a9700947324d2b804a34aa675c02519d5317e0128c5e8973009425c4171804a05c2261c025098524a60128928928300944a047cf804a1f3a52cc02514b10abe01282ae87bf00941ef4d45804a49121ddc0250775268e01289a282b300940ac43c3804a0f0a69fc025217532960128ca49a670094a0d4d2d804a50ca693c0251da92ce60128b389a4300946e74d1b804a568a68ac025299d1ace01286b2814b0094052434b804a0d2a674c025222d331e0128dc4994300946d94c9b804a468a633c0251af50026012800895a7009456948e1804a2382568c02515a129b60128a6c947f) (ReplayFast.packedGroup 6 0x128c1c781a306324bb437a815f21d6563ca768a7321263b8c46380170eba132c5278bcf27ed07fe0d182b90cea15643d981a30cea0c544e588a52a5211b488741a386320ae42ab8383071a165c32281ff03463d3c661887b19a602f4816851125e107fe32282b90b2e0e0c0ff831895772c3c74d41ff83fe25fa322c2b90b2e0c6410d906c86330ae418c831b07060e342cb821115762e9c322821b0af2294c528890313c6443c6494abba61a0c6e15c831b071e010c6e5431b83da272a18cc1a31e950c566b594db1dc50ae697b8af518b22bd429a8d292b2602fc2488319062a0c6c299801500322f3415c86f10dee1bd457b8abb1a5e2e1257bcbd708212aee81382cd0a022e645e793a88573364c69484912bc61ffc8b38bf11c622aeca948af705724ea25e6c491180e300c83e86f10dee302c8d58bcc97e3091c66e945895eb4bdc57a4bd799a6329a5d3c85f13e92bd629a86748f6733243d944579e9e115c74d4ae997ae0ffc5fd4295852a28a2358c6ab0d6233a46a88f04938b175c9ff922f27d9208657a882115d124be49789c4970f092c7334b5b86220e522a2c5451cd125f64be8f4e8c7f4fd484c870c8b0b30547ae45379c9a13bc698446987063b521f2c3e510d220d4311863287cf30cc70280351cd509de04482d11a0d0206297853b0c7e3d6a000c03320ea31245898cb100024614969838f01020c6c1e392c91a5209dc36195f507cd09de658907518922c4c000918525924b4c69490eb071e09dc6be408198922c4c83a8001230a0e3c9698cb100664b449648c590a5e14c429b8d291b2636dc2348d7d079a43ac04083ad04ed0206968853718b20e3c53b8277010200846ec40819a722e9c04044699cee00ec754400198922c4c2488cb120ea11a41c886750ab22e1c1c28b5b0abe35f44348351000231b45f885490bc6181c2c2916510021bec19a8465278d11a62488cb118922c4c83a846918922c4c964907497e300045c38bf118da2d6c23385490bc6157c67b83349a4f334c6bc4d098ab218247774cb1811641d2636ce7b00763ab25f8cea5007639ca5c3ceab007639e25adce6d00763a7a589ce6b00763a72560c55f1809231e8498d6b002e527c46349e180f6447a482cd6f0a050d4e6f8802b1c3a176c4f08e211c3e0d4c70d803d097638aa2f9d1ff2a4617ca459c095012e06aa428c01913f51efe37487bf24e120e6a10955907d91da6658806f1a0509de6bc8976818309dc1f486070c1203023adc04300fd1c5e02b807e83af0ebc13b405380a601fa006c75b0e8a09c40f48c6d001a075a353c2610d27182405a8632821f0de408741d5806a1be438d81d4898700d42a48850800f079c138829d0ece1da43ad8717000e34d223fc56908fd01fe03f808488df2fc4842903c88a7114c53c83ff121d114e20083fd121910ce0178ad6879f022474d83b7886628f2143c089267e3a6a13dcf4f2afe3ffc1b98fda84c715840f59381243e435a114d4c71bb907464598904825f241c5348a2d2732295a052c05f107204bc13189f9045202940e881a1032209ec09b84a50f62130c2998cb484f7017cae64263814a074402f85b104da0a0cae64229814a074402f85b10ad647fc0f18283042209b42b5805f03c604dc05285b103a204bc74d89f913fa0cb456084d508a60e345ad40a5814a155402f85b10ad6071435391ff03c6198432d864f1dba18746778623186a085434987b1026e0b344e98b1308de0c4c8878ffc814b017c05281372b99029602f95cd00be1a9c1438555034206442b581c50452196c05242298cb60a1c2b581c51dba2ce41148033162508a62aa828304de04bc02f85b123fe085465a835104523d542a88f4483a315ac02f81e3050e47fc104812f0b62071413185550cb6187413d87e1186a2c4c02281d104d60f3c5c38f5084c715ac02f91ff042a078c141813704de310409785b104c611fc8dc88951a120edc8b4940704510ede2b5805f03c60a0c143813704de47fc104812f0b6206840c881c50a660f243338351014a08a2131c05f0ad606440d085b103c60a0c14382630ce639641db804518020b346b843b780be47fc2d88f4f1cd23d5c7a284550a89098e02f856b0b62078c141813704de310409783b7112a342413191690451098e2b5805f03c604dc62085b11e9e0d4496c82629a1330cc7a243b78ad6017c8ff820901e216c40e28557008a0aa4018923d0b4e0edc8dd42299e8a3d347978229061511fe1c3847e8a8b3c640fe8f5527ea1d443c591451e8a4b247018443aa9a3d2a097c56b00be078c141812f026e47fc12385b1034206441048cef228246cc4ce8f51008a3d142a2844f08863d3a677c56b038a0f7a221c6610886199c6a24545848e15ac99995cd0112336c67591b310aa23742a2804507a2292a675c16f02ea06aa427c03f28091c6672489ca86c7213c67042e3abbe2702084c21f0db501d601d810905c5014602883630e3201d2604c0f504b64a620bec45919dd046608c817c847f08fc833845f1dcd25be38587de817f02fc4b78f9707020c5205fc38108ee02fa4b7c38112de0c5418c852f063600541a684771f092e9e0dd910a92df0e0418c831b062a4be462c852f002a0d3423b8ba71ce638347ca80d10bc6302410f896e974f0e0418d8015063214bc1a6847718b2)))) (q (q (ReplayFast.packedGroup 6 0x34a092c2cf0f421bc43568b170426049258bd08127d61ffa092c4d5059e1e8416582c30a62018c94e8977024a4e4a589c5330a620714894806305960b3c67e428d8a6614c40e2828d014a44a467e47a18a661bc48ff8819225e00841618242856b190c40c406386a2222c3d8835106560d4437882d116da47d484094210f42018c9f590851a361a341658213059e04dc0de81ab056a312c3368dae9117222c10a881910d23d1a463d1ff118e007c0884af5880e029255dc3510261222e43485ef15762bd458785910b1a222c28888771a9200ac2d383c700352c3e434888b0c392bd62f78ad390d2345255dc53b0a7e14cc6334a9f90f2307a548c23b18f12a262528f4e915b13cc35c46bf811246fc74d46b986720eb467c40b78d721afc2f54099816e02620edd0b303b509f613e88ac84b7096c49444a984761cfc2549224950f3c347078f9d164e3e8252acaa1153a135c54f434788ee0d1a529c1c31e6d293e4779014949b3e1c7058ea31f1e3e2c0878f089497289c3b68a1882b305645f3424584f20912179c2f30379271602c8d6286972b8c6e7412587921bc443486ad0f2a0aa42ab84d50de248bc16883cb14964bc42eb8209138a12444bb8017003e009c864834b1a1e0494a8692ab169e3c3a525d12517fa0f1400b801f004e34ea411c0891ad23a6a34ecc39186e41c43be87ad185654cc9a59217246e2ec41918491250629322eec5dd0d3a208a524ca3d139e01bc483483983ba016c41c4a299c5e430a349c6f70d25286e37b81a493c70f2c069494f8336064c5694939843a275a30ac63d0c29240e6208d5a918f508441b48c590d2195c67948b5a6923142452c04100fe359486c48a19bee118470b434983da32d4a864347868e0d2429d95f8913303d494c487b8cfe38b2438c94f205921667c68e711e423e247c793f5212a4d92362c27923aa392a18cd4131e9509268a0831904911a4e443867688a305647824419a656279211dd1fd282e47c206dc21f13ae13541fe83f70476272410d819d0832124406d89cc88331ed45448b2d23322c4211dcdbf04362d020fdc83103f6080a080c19d00f60e741888859053e190c14881010d2657b2080c19d0c860a4403d839d0626216414f8cd711ca0c441cd865f0de2114420c823b020202f44a744518d921b148618ec1163652ea20cc19d11ca01ec1ce831310e2374c3648e090de22164321829f19ae41d410d8293043e032c16982a71dd636fc4cc89d5162e10647c3410184460a4c6f08101046e086c10f80cb05a64f3c8c584d508a2494c58b8f831f0d114683a8dbf278e40eca8395311dd64e3c95985e30eea11443b590ef18e1216603d839b0f6716b495044dd85a6553c78c82a71acd10165168a3109ba10123cfc20728411d760138d248d9b34a48754671806a102a322c97f0f3d0e9635090c482c717e40b1433d867a0e92006c24b0019058e0df8162863714bc18d452b98922c4a288c5970655008e010802289c321a45bd44cb83821382242c4ef152100de01b852a88db0bdc5bc441b808637d21d2c3a514b10eee6bd8f54870b0a4c49c43638de2121219dc4911f990ca61a88c84863714ec19d42b9857207a4230811c8633092c1278e98862b359427742e3875a336215ccf570ce23eaa0f4ce9b1d5607a474a42499d5e3d0c1249140832306440d083ba856739a45c38e7c82430b24aab40e185c627ca069ca510242038494f82b3145229544d7917b01a6294c90a890323ae32f424883fd1472036c88740e185720acc5148a5101a6294c90891d7120632f40dd80bd01c10ae60908a5518522942070ca5101a6294c1fe80e100f628e2159c21b1396048452a8a5101a6240c529821113c648fc525423388360ca2114c9af01122aea0d1c2332595048609082c3143504861688a51135e06cc09f80d314a61bac52584e5059e27d4587913b114e440c836877723ba086c51440d3843a068c14980d314a228a45258ccd024246ac52a4121834604846bf41a3945229443778121043e240c838877d0fde08a4a458a490b9621845288a290452068c07642298922294451490710efa1fbc52680d3145229443778121043e240c0da887b03fe068c28d83f91c6629220ffc64121e61bd444888b50c5a216428741a398522952090c59701a7087c51c8a291206292c52892b905f9006e15c812101a6155c81f8383071a165c2c782cf0d9a46ec00a801b03fe294452a8a4b1396138ca8691ff1132084c94e910f034641420ffc58f0b2e07fca63821b04260b3444d91ff135e14045c5910f06c62a1a0ffc97f195e15049708cdb118a443c1df41a389aa15e45298a511492377c48140d386360ae409080d31b9a417c64b82b321d60e140d1821b059a16b42808b8b045236ec7a841a39b9a32bc4bf88a5118a443a069c2b9071e02fc18d8121034654a404181ff0ab2424c31480150032459406994c7042607741168da316c1034e4bf929d01a507fe15c80bf0346020c1c79529063634a46c990eb03fe25fc680929d1906346a0ffcd29063602fc669882e83470c6c09082b91142068c69490eb195e334c59141a38ab218a48b28caf29ba2c8a090c2b90632068c0ff80bf071e128c18a8e57105e334c7208deb0dae1b24694855921263b8c00b801b078621e42808120862b0c6483682b903fe) (ReplayFast.packedGroup 6 0x3a8ca868bc31f1a541c0238de30106001412394551ce23e3c2a78e0b1e423c242cf808f009a073c8708f8505f603a49ce81cd07bd073e2238f20800b5434a83866d1f0e3e3417680471bc6020c7058f211f1e39c4784859f011e153c223800504b23cdc34b845b01ce072c43681ce888f0a9ca078d670196327a002c0371f0a11648708f37088e4b3c002445b9d46420c7c744479d46320479b443980861c5a202c04100fd0f7e047926b27e90f768ae87ab22650e9e1fe8a84872323bc74e84591ed10e16ad6848312610d6e9798dd704790d4e12f9360868f0e041a3434b97b239a2196d52f07ba36fc14d832c864f13347a7430993f24e944e742dfa02a293c80d84591d910adea9e8f568433140427d83cb22a20ecc44380fa82a73cec1258fa08297292c523412f803e005c03f40c184d62292023c6610aaa185c32d864f008e087c2cb85ef0b1a2c3c3c28869065620d461a87e1043a04bc0a58535074e0f3416684d505be30b4060414b808e04bc32d85ef106a2c3c68e412f8c9e011c2cb832b10d2155432d85ef0b1a182c33182151dba2bec1a5826109e903065238a410f7e289a028d5390b11011e331804702960b2410d80511032193c32d86610aaa0b2c1628c990c6626040448c9d0b32181ca3e80c11e9e208c74d8c111b7e11041c88e692a1a034471140c18aaa18cc3038c990b320224434866101a645441c18391062603041e383ad14ee04bc4228f8913ae275420188f88297011c32d8555044208640a582d1059a06ec4f0898082970864028866302960e0c0a982cf0d6a2b5c1e8822882a7011c11080290432052ca63838300a2193c33186610c2e054c7a782b70f6a454488742b7808e08641c1864f0cb6348443480d32252067659c83ca82a752a456b8a5b1fbe1edc15f88b109c624bc33f83090d4a4454245883d1d861fbc1e88cc30a35052e0238221043252a4028864f0cc2185c0a582cf057e054c4978a5b0cfe0c240ce848c82a7052c314804704320d4402888190c9e196c331886922522ce456e414b82a616dc0238221043252a4028864f0cb6198c2aa857915ae052c35a86270d7e0a1c98388692252537459c83cd1985052e0a986d10432011c110865b0aaa0b4c353898102960ada0a9c61d008e088410c8cd30c9e307c2c780510cb615540a98869186a1f84714430994b63f7c3db88b109c61a94940883f0f7a40ea0a9c221005220643318579198654340a9424389ba39a210cc047044215545e085990ad2334c3278c1f00520144331857919320b341f8834902a752a44eb8aed13324e7c3db93071629052e0c789e080a3198c327804700a2163c2aa86a7290504be7288dfa80a3198c2aa8cb524da09843318555196a1664936865b1e6235543468c98808f193c3318555008e04bc0288cb5291e0a3a097cee10412170a028c04701a6163c028864f0cc6155409783130d4e3702097c58f079601460fe82190c9e196c3318555186a2ce41048308808f07f410c855506a6084c02386910c3a082c77082090ba2175c0288607228e052c0a9808904222b5c09792c924c2034a023c3530426193c32d8555008e1f5c964870901a6470494e821102220f2c30e8b3904161d5c9308326808f155432781fd04320d4c2c782430426196c108804719b6082430e8835186a1f843a38cef2b9a00842c78661098210e400a85550c2e4cb4166812f05be296c7ef835b1d4e3e447928f7d080a111c3df87f086b70d6c6fb84411c190d6e1ad8e5d1d463ab4aa68e9686b711047918e731f2e55347c2405183fa0864a2d8e8e808f0d4c33182110aaa193c0fe82190b1e090c1098351111a1a9c023820f28b63b84747860705a60e140ad812f23661ce494c83d10c89011e2aa86a70cc222341a9864f03fa08642c782130cb6030c105861d186a0f7c3f0826b059a011c24a838313c5011e0fe82190b1e155430e87e10cb630d432782430cc20d3cacd812f1742011c18989d312fe13f402888451c850d4e32d86630cc2155430b832b178232d42cc8f310792084c33d82110d56083c44681a1216e18cc16682df12ee543468f899913b24a044ea412f8cc619842bc8e9b1e9e380c09784411d0e3fac7fc954d1f7d0d2e331802b042a218a193c64f0b2e163c43485550442090c10785550da23b843048629197d090e3138ee10c450146562897f2072413c76d8fb91c8601448284125909e3a7206bc0b307f2035a031c327213d016e092824323fe008400f80151032508414982cb059e0b0c2ab8533038a0b4486c866d0b2a2f84ac6805b22b61354031890504d1016e2998125059e0b2c336824323fe0b4486c80210aae20641618be12b1a1644110859500b6348ca1082930d660d2c03183ed07a2272434e8bd0848714cc29881c52252090a146c35b08b603dc5714243824a090c109821504121b2c031868b024a0a0435982cb0aae0b441e88ca71569090e167812505960a92092c2cf2766090c5898e9b024a0b3c1618557051a43847fd8544851b155c74d83511eae3d142138f2e84872c4c09285930a660d4416582cf0586155c168942123fe20644748021162e090c14682490dae088466995b71e95049658982cf0586155c299856b05a2049410f8215240647fc1a980210486436412480e0962f008486c8b2a824b155c09287a187a2)) (q (ReplayFast.packedGroup 6 0x2fc7308f8680ef01ec7058305000a0d440658076849f093c142c05f1eba0d4413bc0cb04e339c46268f20849f0c14003424b860a40642a8854d008e4162117c53b0ad64e9a0f2c363207a016c65a41e381123a6c0ead49d14cd0716a6485e681eb140407a417d95e2407c58a414394f6535c51b4139976e314c8088b36826b087c51a411fa63a3eb208bcc6f027229ea089c89b1b7d03d65c5953680bf22540238dbc804b228c19d8f9c801b16742af82f70a921fd402782f7215e1be420f81432be1001e7ae8007001a31a4297804519b6017c27780890ea6009202fc04502ea0b344ce4025845e078a006cf5d000a001c07a800d188200941cd857504ca336ca06805e804b199413280890ffa31047c7815b1c1639c401a8e7f1f1a3e24350840b1e4100367ae8007000a003407a80250226097c1238381071e0d440e48045059a0b3c829811f073e04d47c48f8f1f0a1a5c7b68f8b1c1621647c68445009e045c3508704823f01142779053038a047c27d8d931175047e1e68f8927b62b22089c0f51132009402291b3180207146c985372b6a0c645cd8f88804b01142ac826b0d4e009432e8089253203cc46e934502ea0b44078938503ca18ca006cf5d000a001c0068f8681eb00348dc8f868027097c856400d801a011413281c50d3e048c39c879f09221d746df400d988212440e2800d1df2011c1cd914b04d630048db80450112230413b92990a6e23741e6873907c60f12006c491008a19d42b595a9070618ac6df4007800a3d740068f090026124400380f504ca19d207ac0f50026152c2b081bf1802044c7c28f8d05f610fc2fb811f18c21fdc403859d102e3de46788f89026b0f1c069411f81ea0d841bc8f6d1992382a089c0131f1d03d60038f8a81df15247c6401384d630042ac8045092209dc42a88dd1c8e36fa006cf5d001a3c240098ef91f1d004e7c38045071e0e047c78e0b04d6311c93c8f851e6e03bc7b682f7009a06fc73881d5011e3c82006cf5d000a00341328c010c2e001c6048a530ffa1a5c7c58f091f0a3e3476b8f890ac20bec3508ae51e4100367ae800d04be2262006c005001a3cdc7a5926d1e12092c579400d9eba001400382471e963e2c7848f37001a09c43b3829c800f004c123826504d6097c8dc92c91f1e33547058f4b1e123cdc61680068027004c8dc8579008a011c0898215042222344eb92f1041e322c0d080f508660c644e38af927762bf2089c047259215e40228113043e086c29289d70632208457e4113980246cc044804715b20b042ed85f10bde101c4948ff31fd63fd47f78319158d043637d87108027195c08640059eba004c00240f7854a531c14840378cae0bb4a078ad105a5004e009803701ee195c132810d808a335c68640f7806e004c2d8856b04ca336c02f409fa0a613bc5e240378026022c00982651a1a004ca83827f0026541c01b82651802072402280f31f0a1a7c0bd8ceb05a23e240558cdb0a5e15bc8758c9f1aea46ec64c83cd1f1e0e7c2228dcf14d2045cb0293d10ea900de009950704ca081c01b827f00bf33ac044403786aa004e009890303d9004e0228013180203dc08f4013a59246e42238047006e07f410a86db002605ec42c4037a59246e4a86856b19b6111c8ff942100be33ac009c0451f0e3e147b68c2d087e1f34a6c8f36800b3d7400980430e2e3d740028013259230746ad4013800a3d74009844703da011c751803704da08547a58e0b1f1a153c0f685572a1a15ac1a486db0c5610d45a44037842207b4a868037042a1ec201bcea31e9607b40238d2f088e0e347c389f108b23712009c0051eba0a4c75180130af2011c01b8f85013e0bb4086866d042a084c36d929d2b1620b4a2a410d808e3e3c22c866d1f0d027e0098ea3048e3e340238f8f0a9e382c12c8f370d2e039c3368f871092116497440378026011c7c78e0b1d46027c7c6854f006d027e00980471f1e3a8c12394550d8a0854784866d0db63e1c7b68c2d02f9004e7058de303fa541c7c58209021a3c840e08f8d1d4639c400993f5011e1d443e1872302263e1417d80e90e0e0124034804f013e3db40ad810b19ca444479b94550d6213fc9ba4113848e31dca2a8ee31ad6190460f410daa0e3c840e08f8b1c163e347518de303fa39c49fa808f0ea21cdc00981131f0a04d408680e70c263cda086c7230e6e04343834135aa0e0bdc17c8f6d1ef2444416e8f3719ca1ee2086ce7100d204348478ce505ba3de2089c7371c160bec0748707009e044c7b68441017e3e1a009ce7127ea429c40587510e46023c0e085491a7a434c05192e30afa033c03480cd02ba059467283c71ef20be43f890250e0e1a0407280e912de12ca002cf5d000a4b2421c808b1ab500167ae80051d46378c7058f21002607b42238f4b008e155c8ff8819049e3e3400a802105ea153c14290b5026a00dc45a8f84802750847b6804f05ee07040e481cf1f1a39c479b808f01ce1c0c37e80130e020f7c39a87910e3e116c7c580470cda51547c788491f0d116e40a87a50b3e0bdc0e0935d0a92157c8e181170e861d6498192ff0bfe1dcc39f9372888f07b40238f8e85eb50840e4808303da218c136855723fe206436b8c89002a00846a1839f13b6045c4fb4285850a155c2bc82f5196a0e346858552839f0bb412c938a800b) (q (ReplayFast.packedGroup 6 0x16402a807b0052087c58c821703f228e202cc07b2aee0ae402c807f992208ca02cc07b2ae6084c8e280bd05722d7c014805900fe2f2424d8dcd0d860ebc9468ad704f6071a03fc01504263a4403d91c5017a2d7c2e983ad00fe0ae45af821700f600a405080512af9028603d93050ae22d7c0148ded00aa087c4eb8d1f060e2c7c58680a122f50c1e1fe87b72a5e0984936407f80520c1a02cc02900fe0164183cdcd19a50ae603d92dc84674b741e541f9823a0d9cabe41c780f6430c7598216838b195410f83cb02220c1a050c0a11409063648c8403157905ae2f18c4e826306d40e2404b809603bc098415d95ae452c3ff40ef8b2e281a025c13102be087c09887d7071e21a4069804b0ead03965d28b9307f2252a067c11d0dc60d5c2af933080a3162402884970a0501ae2088038809714c429f9164807301ac2ed80391ce20d1c0238f8d1f12382c7c79091093e204c391878b038e012c0b292e31e41012e0038ea280730d1c0258ea3000e0c1403580471c1600e47c685db1e42337c5aa85ef0be22db425c816a80970d1c7c680d320e601ac02384d501de3d741e38f8f0a9e41cc73885db1a7a382c7bc82f90b3a540c86a87a30122033c066880b02ba429c85787bb0e1a57c479081c103f2454c342804b0e1606343ef87af0ede12cc90b90ef089a08cc96b404b8096039437c40ef80d6011c2ed8f211d7e3e3a035c06b1f1501d615c8e3880d73e341aa8f790b3a39c404882f9068e382c1a48359000e3a8c01a821501de176c79090d52a061e8c0e0880b00d6033c0ae8075214e42bc3fc89e522860eac1d480e501ce4c5c3b790ee86ab15e41a38349109a0d647ae8e0b06f23e1c05f80071d4639c401a8f8d01de176c1e38ce50f263c821a4c359000a08547c680ef0bb60d541a4880486b30d1c7058f8d0bb60dc466f8f2086ab4d6c4cb8f6d28423c221a3c21f26de0d1c9648f5d008e40642ed8e711f1a30843c38349901e434c7904347957608542ed8e71068e00f41a44347868e0d260028f211f163e342c3855d0ac2480c7844347aa4e0c2c3c3880f1e42434c7c6433ba7ea3c82195c5971cbd014e02a80868083010402942f587ee462c8fb80068193237406442dd92ea25c42e289368573311471a83611c890aa61c4850f08fa271214ecb37165a0fe4496428588a6344a13bcd1113dd09c648c895d12f208ec4b9422baaea40320d6c6530cbe156435488351a0e32641544183a53a20e20becf731e52024c7884017804e005c64541358d66329427d40df81be0214045813503d605f43368f6482fb021404581c902fa19b461e417d810a022c09a81eb08c219b475540dfa3623a6a042c39108523d8203bc2b901d605f406f8077010a0cac09ac8a11c0902160f393f880ef03ac0be80df1d360214043807681bf037c74d8f5708c204d20bed03d086a49b206fc0eb01be09b4124851f13fa27fc4048403043623ea06fc0df0f8104d615c897d0726447206fc2bf0cdd021674d821700ef46bc88e4055830604d406f84d500aa084c10d807704563d740428f8706de347caa98bc91d65021603b805500ce086c109808501be04d40c1822b1eba087c4eb84d50af2531c2488271223e37ac0d6817d19a61b0c4c985ad073e19ec25e802f04ee2bac54187dd162909de37682770b7e29fc5788cf515dd09de32587b7260d05f610f813513ae02142bc8213043616dca79817c84e32bb43258b1f15e22cc458a8359103e236a115c183026a01dc02a8067043e02141e48047298e0c143d88007005e34bcad4801928a627020c1c05500ce087c09a80df09aa01dc042821b052619b4aa981830db630b20c1c07700aa019c04280df09aa04d410d82930cda5094aa94135800a0c1402a80670196017c09a950d0b5a09c4002830500ce519209ac00501be135403b8055010a15e4109821b052619b409a836f1f0d04d609a81830b7e2d344208b52826b087ca8781348307289ca72930681bf037c00283050f41037e02a806701be0c1400393cf1f1239c46d98ea281bf01547468f5d010a011c0658e711f123e3c0e3878d0e4a4ca47904085810a3d7402a8f8b06e2317413b40859f163e347388077060a00144e48549010a0154033821f060a00144eb80071bc6032c2bd8379109a3e1c2d680bf17863c241e3804d1ef20be4add859d0122423c1e9871b068e42bc3fa86f91f0a1084af84085860a01dc02a821b0426001c03393cf043e00144eb89c9134a26fc4e389d50b7e474c1bc94d680ab382c7c680291f16034c0428f5d04560f1c03b80071afa010c06585491ce23de417c859d211e1c8c10d80df185e10e4664807f1e962f0c7db80550dba10cc3a08ddd0bea489c0c1422b9f1201dc04280071eba010c0658e711d46086c617843900fe3d2c02a8433048e08ac9138f8e810b382c014830500ee032c0428c2f1ab6317462085ad1d460b1c16e8d88810b382c142802900ee0c142c2829d00b2021402080cb1f1e3a8c86382dd8f1a1c946b0429d860a0b1c7c58ac11ed90a16705830501a611c406f80dd060a0f441e58ea31aba032c7388f8d1e423e14047844b1b31093e1908015053e077203bc28500f6093c6f180cb1ce2382c75180770e1e1c4c38f908f108e3de47c483c705ba3e1417d80e9053a3db402787f91e410a767518305000a) (ReplayFast.packedGroup 6 0x87c10d811306a21664023822d0426531c21582430c8600bc02c805b23fe267c00f866701f5090e02a87b707fa393a116c21b022601540f5822d198a0dac1af85ad1fa108b60148e0283d7015410f81c593ae05ae1fe89d482270d241aa81130052531c72b821302d6071402a821f045237ac66141c580aa2b5c4178e6508661ed43218059046233645048cd3003e1b2436895c3078505ae0148213298e044c1aa834903d605ac56b8e650866016418488f1065a10d41168df3072e07141cc422d80520c24a978e5700aa087c1888899275608b4121842b2112275c26a83f7060d090ea978055043e0b4c1538243064e2bfc4cc80db09d50c9e014907501962f647568d671d2d090e1848055043e4cfc8df81950536466454d422d871a20ea0b5c1eb0052084c72b94c702260d541a48055043e032c0b58311045a52a41698089050e078c35f94ab054e41d474d87750832065488485bf0106090c0e485ad04020c9c1c6856b1e9e3cf441692b2864f00a4065834b1ace3d52116c349022600a40b583110626084c72b94c706aa087c0ad81bb0f2e5264160822d0b5a43f48ff8c9b0a7214ec64c839b051223442488d831f6a13541b08a691eae2ddc30d8a7c845b00a40658e6900061c743928679102a08b478c95292a9e0adc2cf83830a9e0dbc2d9422d8052032c7018ff11e0105ae01482131cae531c1a4816b0f2e37cc116416b86920f4426a8029022605ac2d683970637124411cc28701da078a0f5c11306aa07ac1a4416b8052044c1aa80cb00be0f9c121816a83d708c405e80290426395ca63915101120c4483a82d303d62b5c73288e5047221c20f5c23105a6022405e802901963a6c0ca808304860c6c4388db51071044e10f81eb00aa044c661414b905e0152089c14b069200a40898327073216b411643278692044c10981eb029608b48ff8625038b007c0e2411386aa0d241888367008e052c189821303d60b3401494c707060e347a7811300aa087c44d811706de47fc15a84ef086a4acc1938a6686df00a415b954f0d423d441908adc86cf052c7aa8f5300aa00a410f85e313ae0d2c78c80550052177c4098ec71c050d8602a802906c20d9c715900b1f860f547f2436780aa032c2f18e8b1fc62ccc67643619fce178c7f441eb82960d540f58348845b0d8473441eb81a607ac434836683d708b411880bd042620e41b881ea86d321a44384231805237aa0f5c029043e2e2c2808e271f662afc80281eb13ad08b6284823106d208b20a5c35506920dbc0a583850a1208c4116c05904590e160a580bd06de00a46dd8deb06e34544188886910e218a433a8d290702334a116d4dd19a618c4694414b8052531c1098217029610ac1b887b7005e08b45b081c904460e421b8c371045a2d84111838486e30a641b88054870b10ac02a8391070a07241fb8ddd1c9d0dbe014858f298e084c1b78369005e08b45b081c919b6088ca4c814b07230e145118055043e47743ba910907ee470c4f54385936229843b68a1c86df0dbc02a821f0f6e21a41b3814b24b20a641b8c4c91c9d0d9e01480bd1bd60d9c8a8436f80aa20bc6dd83698a1208c42ca805929b908c6109823086cf0e341c1854086ab0d241aa82cf05a200a41b384a3298e0c24732843506d202d4357436981120e3402380ea86cf1bc456b86430ce6011c33b435585a20d241aa82cf050e1bc41b4836723f2011c5d7436985a200a40448e9b032a1bc40f1849101da13541e883cd071a0d8c3288b39296254a42b7894086cf022474d821f0d7e01540f183f71e9e36fc041836713ee26c40858a5686cf1bc405e83670c4e18b443843678cea19cc2ca863d10e10d5616882cf04510d2610f8a4500aa00a41a48deb29250d2601483550b5a0d2410f89c92a5239a436d836086ab0d241aa835886c300a4065805f02d63c64626911c86b30144544435586aa0d240148213298e190424783cf059e272455c83591ea2379c56e43598052077440c81df002a2f3c297909f1d850d561a48029298e0d5416783ce86af32d4023805a86ab2d84111807f045a0f3a1a4c029298e3acc67e8b61045a088c16682cf00fd05ae02a80291c0605ac73442b7aa52011c15b8e16868f09646cb40878052021a183d17b16210ad615a88628573103425842a9875a1344441427b87024a72119ca7709f654da07dd15101f5085e10f925900a9071e10f89d700aa3acc1fe87b682d73c045b58f4482970bfc02a40dd97ea55aa050c5fb0bfa1fea006c00d0e3501ee9ac908e80b31ecc014c0a100f655dc8e2821316be037402c80550052032c6bc8e91029634a433a8d2722be308c0e38a391d6641fc814838501d6085c1dd8889023a313477e816b1e51085e02a807b029647140e38cfd059a028451c83d101b62c7a0e3c07b16be028402a8059005234a469391c50cea364c15486f1029635e406e81c707fa2944a97907f03f306a41e841c796be028402a80290296084c6bc8e91043e032c4eb83bb1112047436f83691e51052e0e380a196be016402a8029199234a4693407f829626b202cc0d300f60164119807f2aca0ae41e8812f0ca2197453686a9167220d425e81110d320b048a8407f80b20ae403d91c52aee01fc0508029058e4aac75941c796be085a050cb5f0572085a02cc0551af20ae45af82131d22))))) (q (q (q (ReplayFast.packedGroup 6 0x16402794c704b22d8c1c08213001604e4aac814b017a532c083414b80520164a63804f04b22d8c10981392ab2129c13290750196052c6b98217292e25ec994859f0e4a036c40a8c3d06424d94a9b413980b20bb42488331070219643358cd30aee128c02c8029298e013c12c8b6305da002c10f866b09220afc10994a9052601540e481dd03be352c00a80210a5e14ec2539167032a29a46e78b5d2c0a0b943be87750fde442409c91c30a32315c2738aca832b01641328d9d0642065402c802904ca41d485480db1cb9065602c802904ca41d485480db26fa39ca06dc47b09561c6c39290af102a0eac7c0805526123dfa02fc5ad058d013e01480590016395ca6382ed1a1a0b4c47281a30426017c163855b284245e40278873194201ee1ce836d0401013e005805905da0b4c153804f04260b1ca10819500aa087c59180db07a1017e02c800b05da0b4c1538d0d009e0d2402f81cf032a01ec0f583810202272a0b5c16b0401065601483552a6101ee01480591a1a0bb400582d30692017c11b81cf009e395c0d182a7298e239403d94dd032a080471f835503d707ac100419580520c44083c0f5139501ee153800b00b20a4c014810700f60e6c251944314ee0436a9b825280f700a403d41078052531c03282a7001614041e38099006235cc03dc201038e0d5471f405f80b20bb400582d3113e13ec005802900b20bb4169889f1cae32fcab686d11a1a531c32182910b5a334c02f84a32256041c03d405f80aa00a410f82011b022e42027c02900b21a7c83a400b8052531c02c8213059e3434005804f021a065402f808920e9065601494c704260434ada868b22b6190c47286f10586015410f889702120d5c6698af705220f344338027098d043632180b510ba0d8202fc04f001600a402c82cf1a1a190ca6388e50de2015410f915b2b6a446c345808900be0e04448912b19a601ec08381cf077a0c445628bac820f015410f9451137a178c6ce8a6880f7015410f8d9d2b6d017e16780590052343432180890016456ca638055043e080402f82911b0216b46698b9080bf0164005915b00521bc416182cf10ce00640e7804f0d36015410f909f0a8e017c58e836f2a61017e02c800b22b600a437882c3059e219c00c804f213e151c87081cf0402022434d80550196369c6d583771d72490c0ca404f8f42002e0148059059e343432194c70586084c34d8e57043e1ad4359836b0cda043402f800b00f60ca2005c10d043e46ccaba838306a239ec756802901963eb470a8f2b1f3e3dd40e0808f08b20bdc027800b00e21c3c38a86f9102e041c290410d80b200a43fe907480bf0b3c1b580591a1a017c086832980520b0c10980590cda2f8432194c7043e0f2410083570652321c148410d80520b0c16780591a1a084c1b5866d0c861acc72b94c7043e01ee3128367072d017e34d82c3059e016468686b506d619b432186b30aca017c10f957507060d448d9807b1cba39d401480591a1a09bc0658e7d1bde39b4841804f1cce01c40e790e10e1e398c0868e7280f7032c921807b01a60f1c78f405f80520154065854700be153c9b48e1723660e0c73e8f2d06a241d43c78f7686d71ad401480590d361ff483a836b039e0dc4a988ed706dd0dc602a80db81b627521b7c029019625ec921949686d70dac06983c70d6a00a402c82cf1a1a190c88d87fd20ea124435986ad09aa084c378821b0d36531c10f82910db233642ec859b06de3b5c2d988130e4612ac1b88a6918f639721b8c02904360b3c26a86b500b23434321911b09221ff41b5836f298e0a4406983c719b201542f1945104850dbe756933f22f607520cac0292a62065477b436b805201641678d0d0c861acc16182131cae531c10f82c728420d9e7ec8291079643846d0436180b200a4331866524fa0e6c10080511c710b1e01482c70732080610f820114890d5601480cb1dc90d2634f80588403015410f83f11486086c51380291bd608044d64307873e36e2100c05905260804109830728960d24248805904360a9493e850286930164149821b005237aca548201060e512c248869b07a628e41a483ad065a396c1e543498d36016414990710efa1dcc39e821b0196290465c823b1b9221fc254432d843e0eb4441822b07950c1e1838a4705862862183c9f300b20a4c838877d0e7a237c51e42018052084c6f58059048e099415f82cf20ea0a7c1838a47135a016414990710eee20a43ba876b22121de43b186eb0196512c273832716962c1c5d485bf039643c40c5820103121af49278d6729cd0c9e02c8293019653ac286876d0cfe21ec91490d108b24b344139328860f086c513424380aa087c118c7e513fd08b66fb81e71d29071e02a821f038e2c82089c3a7151d016e4ea89a513a2270c37586392311016602d80290436044c02a821f00b216b436d95290389071e5a1805480b3016402d80290436044c1a88055043e0d742ab853d079203eea6e83f080b3016c0148213298e086c0898351043e03ec01780590f62071c6948c5b244d071e02a821f19a60fc202dc029298e086c089822d01f600bc02c82c70ad6016a07dc3510486071a02dc0d307960e7c10d802902260d4411694c700aa087c023859901f6275c0e3954707fa00bc11883ad162a2a3c59f805b04762d1207dc0d30052) (ReplayFast.packedGroup 6 0x23ea0bbc00b124905ae005894c82c7002c4ab414b801623f20a3c00b126904e6005892a822f002c4b0411380162442086c00b12b904260058900820f002c4ba41018016260a07dc00b123503de005892c81eb002c4b140db8016256a065c00b12d502f600589508177002c48a40b98016243204cc00b1265020e005895480f7002c48b407980162482038c00b11ed0196005895280bf002c47f40598016259202ac00b12d1013e005896c8093002c4a240318016242a014c967001700c4014800b00aa087c6f583f08063034c00580291bd606ec2b6805900621d5c1e58d2d1a6601ea018c0d3001600a4a4c80bb015637ac0dd856d00b20a4c02784910cd6017c15082d10062072402483cd14be0194038938f0eea44241028dcf13d2522417a8b5880e3002c01480551bd60bfa032c00b00aa00a46f5821f14d20bfc02c8293043e0194a448a7880cb087c53e404981a6002c1898059009e06ec2b68029293202e425194c700be239433580bb00620914a908d5702f600a4a63800b279e183c0a3403181a60c4c014800b0062013c02f8059070219b41888049293237ac02d80011f6a085c005835102b6015401494972a6225ec76b87930bc605f4783405f80b2012463f405b8c86335a027c0d30626016400580490052526405d8e571bd606ec149821f05a20bb41608d0d0c86013c2bc84f701ee335c8708c8d01a6002c02a8049005237ac12182ff001600a49e784d52316531c6f580590526016c53d861b1019016e02c829300aa087c95980ec809f00a4005949901760e6ca10810080930b3400540318052002ca4c80bb1bd6016410f866305a2199432f807b0622099c4c0400b8016013c4e5400b80b200c414f800b009e085a005c04900b600a40278e57298e02f42f6800b06e20aa2005c04f0436271c027805900162a3410d8031057e0b54a54821f13ae0a4c17286ed0efa1fbc032805f16890196027821b295236fc28c405f80b20a4c172877f043e275c376805516064d1c59e880d05d218ec2ee404980620afc02d802900b2099483a804f043652a4024821f13ae198c005829300aa032c1008b190226071c1fe83f3065a2c545a2934716162cfc54686ed29d60ba4add823a8063087c02789d70436002c02a82d302d600a472b80590092013c10d81a3298e0a94472866d00aa087c018869122521b2c2e785a307962c8a027c04f00b701643368048809f086c02f80590092198c027825904ca0a7c109805b10320424014807120ea01946f74071805238542a78e1680cb00a470a8dff1c2e38046fe8df70fc6381a027c04f0106086c018805a80bf013c041805b00be00c601480590092084c33182a50212531c2ab80790b1e19a40058e5700aa087c169869103463cf436588c310e6073c1a990ff00ca02640188d732a6614045e5889c80bf0124014808300b6155c02c826500020a7c12c82470cc60424a638079009e163ca54800b1cae3cf4109881900be036c0388e751f423dbc7928f0d1e76153c17b859f011e158c21e407186a2032c07a8e811cfa01c42a784590e2a4cdc73340f586a201641498055043e282c0b2811720764f1c37282e50ef21dd43bb876322121dac414832713ba280c510863b0315036e02c826504b20154757854f1d2e167c72e912d0e363a6474a81631d3d017e02c80290092020c02d85571cae013c109858f04b23cf408494c700f23e7c06d805f295201640248663001601544f689e913be269c4ee851306c9036e10f93c680bf01640248579052616fc2f2903a80b700a41098049009e0e5c2b480830b2a016402486690016087c06983cb07a213ec1da8218809f080402780292849013e024821f0792020c02a81090aae03ea024c02900b20bb4024826700160b4c0278e5703463472027c04900f6199402c4049801600a4a6380590526087c027825905da2d8c02482c70646036c03d81070946017c4eb805b1675017e024807b00b200a40278259001619ac02f855b058e020c07a83cb07a234b427d8ec3097a18547624107809200a46c7820080f700a403d40db80aa00a42488177073a0802024c029298e0164027825916c6099483a824700aa032c109804901b6496c083810d2a62525c4bd8ed726521c843928c3d18aa205c40a92cd0bbe1164755410d8052041c06d94c71b7e1ed410b41078052531c02c804f04b22d8c109804901b6496c005925306e226647cd40db80520124109820101b638e4a10925303d5036e02a802906e9012602a821f009208040e280db009200a410994c700b2013c12c8b630016041c18e80f4820f002c02c866b021a13ec083410d894a00a472b810d0272390444184770da2134a09ccdc300a9043602a821f075a0fc2083c059009e3b5c01482bf0426531c12c8b6304ca41d40058d4b06de54dc3508c3c81b7012410080290426015410f8e3f284254c40e240498016087c02c80290cd6013c15f8213298e09645b1826520ea01542518107021a54c473d8ead03ba50fc41c81df1a960124010868f0a5e129c8b380db049e3e9411f8165123a29a206dc0db08f612ac29385290e361be407480e71e7104364cc83711f49041e02c8029009e084c005810d027214bc18893d9020d043625180590052531c027825916c60bb4005866b057e084c1498d4b14ee13ec08641398052)) (q (ReplayFast.packedGroup 6 0x12449d1408189220074ada8ca113261354357823880eb112c430401d808e0b2c07b80c703fe1bc4355807511c2007404094db131a0802040c6f10d5601d4470801d018e036c0ff86b50ca62ce41e68cc301423a8a03ac0b501ee031c06d81ff010218bc1cd83f100ea040422c84bc8203217c4f940f783fe189c316865101ee307a063c237128208dc0ff80810c4e18b431786f10d56331c3ff94db018e0e741ac836d1705031e66381010402031c1b49093002a346c446410182ba0d62050c1ff014218bc1688c7b05d24cfca4e84030371020604089410c5e0b4435a80b501024b4c3328651059629bc1e8828b052a08a2040c08101160402040c04701021aac663408190c218b431380a10d6a536c3178f5b047e190c040914b05a204ec044834522de010c23d945b0596080209dc23f22da4d24acd80192aee124c1dc909326ed04060238dcc81f712c401440db8c5e4eca050c6ab0de202843178c9d0ffe22143178c9d0d56028437882d10a1e190466387ff038a0a1c0f19071141a1de45318763044a0b0c50f40a18c5e18b4313821b014232747708eef14d227942db86d7038a0b4430b869b29524edc53386eb145a036c175900f203e03ec3be87750a9202c4609872d22120364338820281b7535c24884db23c6474c905877d0eea15e42a487ad22123d6c06d81012476427491c40db8526478c3bc87610162304c0b28256814328b419086270c5a3bbc534862f05a206c48f1877d0e7a02841748167232e02d409d95c701b5028619086270c5a3bbc5348c9d1dc2279416d821b0b6e071430b8a5723c61dd48849137038220c405881b10efa1cf409e87ad0e5a1dfc37683fb19c632dc87d915d22e2474c2cf809d01360be422e846d03f618dc341822701421802190cc9d0c4e18b47778a6905a203ec555921115a9071664e862f16de0b4454e81b1038a1aac313862d0de21a6c5cb81ff14d20c8490891e301a6135426d877d0eea1dec5ca87ad2212206c249850f091e16dc7708b8d2a8647444f2915d0a92427489b44938c82328c11f41ff8c4e18b47778b0f10c106e6313862d05a21bbc0dc86f10d36535c248849909260bac8eb877d0ef6135427284d70e5a1eb440d8071136a26b44db89af0c8207fc35c850f137626c42db8ee123a2550c87d915d22e2269c2a4909d21564a52263c0431b2109f65da80bc84b709f412d44699bb611a20ffc59703fd0b6630882d8863f057c18f44c3836a289a25ec0390401075e29881d688bb06fc261424d848a138208ac24d02290b662d282d887fb117470141d78a7e075a1b8c3c302be0c8203cc37107fa01e225cc3e1074d10062018ef52425015620083fd00a912c6207805889570bbc0ba81bc82a7054c7a744a997fa0fc224fc403230656c224ec0f508062fba03cc3ff00f1126e5ea810c830742040c140a9815228b2216c3892539049e30295d481ef3b8410040e386820cb42168e828133275c17591d70efa1dec39687ad1036049c071809909c603da093cb3509c62cb2071d1d724964574a30803513b2024426c8eb12be1014e023808b024e4b247ae8a4f1e96556c6978f8f1d463e1c48f805301c603a4891849d1f0a17d49a1405386a2014a17acae9019509a653b82f504d20ffc6388bef15222b521b3c99906ce125e21289d48813454406942838cda16443338655024e46e4015856b092e0f2c59c82210506264c10a88c6850753342e68409050651b499990fc892f125c60b85910caa049c8dc802b0ad6102454b844b0a022bd40b84497a3721e8224ac3cb116649820c6c2090401049667d81248017002c0c640e580160392138c00b04e1123e4348a9e891b002c592448580162562142c00b05090b7600582dc84ef002c13b41ad90d206b2241c00b0f910a76005829c8193002c064409f90d2027a06bc00b01ad11f643495f6806f21a401b40e18016038223dc00b129d11c6434869288c321a450d445b8016327a179c00b05e507fe43481fe83af21a40eb41a590d20692229c00b08a50466434811888b321a4437444b90d2306a0f9c00b03e5111e0058bdc888b21a46fc444180162b6221fc00b149110f60058baa8867002c580442b90d236da214c86926f51086434875e829f002c0a7441f801635b220cc00b110110464348d48880f002c75d43f780163b421efc00b1d99040e005810287ab002c57043cf80163ada1e2c00b12450f0e0058ac2877b002c59443b5801612121d5c86918c90e9e4348e088723002c4a44385801624fa1bbc00b13210dd60058da886e3002c28341d1801607421b7c00b12110dae4348c7c848321a412043678016244a1b2c00b15bd0d860058bb286af21a4aff435580162ee21a9c00b124d0d2600587188663002c8ba432d90d2538a194c869288d0c9e434940e8643002c6c3431d90d21a4217fc869227d0bd6005899485d3002c6b442d590d233ca163c00b131d0aa6434916484a7002c985401d90d20072127c00b116d091643487e0848721a444b423f90d2221a11bc86910f108864348876843f21a4a31421b90d221ca10cc00b27c5085e00589868427002c4c4420590d2188a100c00b044106f600581bc83d7002c48341dd8016243a0e7c00b10b5071e0058856838b002c4a141bb801624ea0d1c00b12950656005893c8317002c4a3417d8016) (q (ReplayFast.packedGroup 6 0x210c11080d3023204ee32b819c82331bd410a815c81c31bd442185910b1a034cad4801902750316136824903e500862c8858d00c21bd4398832f00421904287824513f6578419785110b1a23ac234864c80c31bd42e591210b1a164407086cb048a01840f280c501c2018437a91210cda195c2c685cb02320c9456641198dea034c890858d0b22172c365824515a619b41938047078e1bd430f95a9113a00541578daf087e262c53b841a818b038403086f501a644842c685910b961b2c1228ad30cda0c9c32b8293008e00e48e383f507da075c9f78837073e0f1c0cd8193034203141108db105220a9408c884304ca227408dc05104d1018637a80d3224216342c885cb01c21b2c1228ad3064e195c1e583d1075e36c403083ed106e068414881a9054901862e586f501a644841e583af0442210c0708ad3064e16342c886cb048a36c41e8866d0cae1444244927f111a07dc03083d9054a046c8a84061a5b2018409a41f7a18650ba070c6f501a6448428885910b1a172c0fb844b1326108412280e1079600ac1d78837030636c423f8b6081c31bd4890858d0b22172c0fb8993048a079407041f78dea034c89080470b2247e40d283af063d038637a80d3224256a400c858d0b22172c4c9824508421954141844b008e1444252830308fe03845b0846f075e36c2070c98504da092456b80e11c05079642895a883c7176c15b954f0a9e16bc40988110e46205c0f18d05045a3a6a0f1cf7b1ce64c0470641d38bb6525ca98897b1dae06146fb41cdaa623b5c0e2c5db292e25ec61e8c5521a6167c0478185101637dc70381d31bf9070602384c6827f04fc98841b98dea565a0d8c457004502be05780d8832b266c86141698dea0a7ca1f41678dea0854567815d9032190c0238672822b0594350811481bb007406e413b849a10da064c1750191008e0118f448263090410f40239c0604c47a58e0300464b24503402383a24b24043875b1b9a008a098c38f010d00ee0b2803b25c5043e33f87288203091c46883fc81ef2e2c2808bce81bb56d412195aa81b700441ce40b580f62abc1ff83f908062a9c554815f1561028600e86f1284d024ea20802a80f339e473e8e5d1bde043c731406b859e034c168808900d6024c149801d0de248bc03c80b511160284063c9b314ce29945168a6909b64842050c35111160a1405040b5803a1bc488d8fc7201a45fc3e784d51096299c51683ff108101e6378801d245e0d4403580791f8e01447c3937f050901e61a8806b0126222c32b8557050a01e405a95750d6502d600e86f10d6e10443438569289101e60288f8680d7034c1a8807901260a4c0358491050a48dc024800b003a1bc4063406b81261964248829306a20074378800b009201e405a84d50d6603b42e5806b018f48bc53a40b5812619b400e8bde813729a46318a6681270074049888b0d99024e1a88285013612441a8801d001601e425287c51dd215e404984d50d6616dc05a91d314f102d61a891d700f1024e1688089003a07940498ad71d35026e00e86f10ce618f43218675111647e41a882d10112026c06940a1803a0b7a04dd22f08620a141ac805108f22212040c2930d5d01e651983ff145a002c16894a90092124427285170fd2440c89d82c3003a1bc45de9293177e48bc5dd4075a45e034a005c2d12952124434d82c30102002c553807b154a0ffc03a8ab12b622a0c3f6881b0e561fac3cc806f0b06560406a837f016e154401e840b055901d604082d100162a9c03d83ff11260b0c552888f29520124248801d0de21a6c4458215152a02c4541806f01b21c9c39591090ed61fb428e85170d76135410188310d6e0d8c0fb81c9039a1a2c0088aad2a6243bc76b822721b5002e04082d109220074a6b917b09aa456c03a80790015020616889b880930b3c04082d1003a1bc40248aa10142026c26a86b70d162e7c26f8b9681430e1406381f281370b3c024849105960074378809b173e48bc9d1409b859e012457e82c316ce0b2c5ba818b01020b445508491014252a400e8685016a481c04d86ad01b6483c4648ba30e56222c3bd885306c5036e5ba818b171e036c5bb88cf0b061bb40988ca90c7e53aa06dc6f1018f222c89040b5831601bc3ed87df0e561dfc3c091e3168e08545d1409b859e0b0c0248b67240e0e7c04082cb16ea062c24880a10de2026c5c7920f00722e8a04dc6ff097901262488081059e0b2c05082d129520b0c00e869b016a0124ada84d522f60d845b28517027e1fa4881809302cd0126a54867b0d16012426d81411e1e45ec457819511560d845b2806f0a2e05a415687e70fd21fb404d809d0ed61f54881872b055612d40b380d921f6039c2d083a9015e49a205ac87d05fa02ea024c04905fa2dca050c2d1003a1bc45b48a9916fe135426d86b70d162df2040c2cf05960202049c1d529ae4cfa040c2c305a206f4044849101420dc405a84d50d5a3c3c04080c70b2e057c10a8a730526022c1e789f50d5a128c00e86f1245e11444bd949701a237f4049844701d5024e1a883c7070231d40498e06818f08042eb8230816b0dc416880890946007437886b704863064ac78c3b040209ec11840a185a202242518491003a1bc4050922f016a135406e8a550d6e535c60c8b9703aa2e7c9938b9c816b367c69b84188143) (ReplayFast.packedGroup 6 0x1840108861171229ca010c21d00c2002c010802700220e743328032804f0084013801f01a60f4476183cb09f612fc01b84d50016018400f80ef07420c6a01bc01f037a002c030958f0bb60a4c1d088e7006e1bd419580ef061222941c48a59023a00040f480cf2a49009e0138032806f0184005815f012500ce069800b00420f441e58061003e057c43286cd09f606f400884bf032e0e62013c00b0042018401384910065009e069800b00420f4426a83cb00c2007c27d83b310ca172481580270067036c07740278016057c01c829d003e199411c952f134a466458883f902ed008600f800b01a60c4403082a9004e1b344d0806101a6002c01083c7003e21942e483130622027c01386cd25da4aec000838109220044149832b2b1e00e40af854302d207341b3402781a6002c4328021003e0c4415486291a12150a010c0d300160c44030958f25da007c0af83cd00421bd443282a90c522ce46848607098a32fa010c0210016034c189801f02be0cac0de83b48043034c005831100c2007c36682a91342034c00580610d9a4bb400890750dea4aec1c08491003e06f418882a905260f34879958f0072057c30a80ff067a0d9ca9880330a92071200fc00b0b2e009c069800b2b1e0084025801f06220c1401c815f0bb61bd4195886507421b34077801d287e17246b584912a520f1449c95e9004639a406880370779009e01080d30016007c188832b10ca1b341548d090c8d008610e8061003e0084133800b0022563c33280e10735008602d806101a6002cac782cd03721734008801f0626056c0af85db004203240629531292e009c4bd40c580c2034c005958f059a06e400f90b107020c4477785f5290a17342db82a5018a0fdc149803902be072413c810701ca0f0c4f882e50efa1fbc23a818b27be2d1a083c5db1e665144a1589bd05ee157c2a584ca80b70184005958f059a06e4364801f21620e042e682a50072057c1e2805b04f217cc9998f3328a250ac66089bc80b7002c0af80d300720a7416690b100c2563c0dc85c90d920a9406292ed003e0a4c188831300b6041c26a898b0522067c6cd4107801600e40af8497077903860dc82a51a1207846af40c580c2034c005801109220e6c976801f0622057c062812904ce1a9c19582d1193235aca108e6e818b12449bf80618b2e002a01bc4d506ee053423e401f8016165c069800b07a213cc1e5815f0dea2194a11801f025e44d2019ced720ea176ca4b953112f62c143c9402b9a063e6a005c21d0015009e76b8792804300cc064907480170084875806100160d4c01c400b8016091c01083290b92171c37a8e2505fe012403086d10b9a05a401c8277086640ac61395311dae525c24882930bb60994000897b0f260614217944b1bfa072c13e400b80c200e41a9843303e60a6c36880210dea00ac0058027054e0b0465f808700720d4c01b94972a6225ec2cf9153229e429c405805da612384a01bc03906a6173436881c92bc23b7c1ae834b1c06034416e402780c200e421981f3001609dc1a9829b0dd20b9c3bb882900561b4401080d30bb60b4c0ad803707a2009c7268c0121c235ac00089bd28563b5c3c98272804f002c010806100720d4c21981f304ee0b4c04380d300560a6c37482e70eee20a401b83cd07a2056c3ba876b0dae1bd410b9423003e009c74994972a5254c44bd82a5253200044c58d4729360a4201bc08702b6018421986e906a6173436880210dea034c2ed84d502f605e4279800114b2085ca4b953112f619f486887928017018401c8353086607cc14d85cd0b8e172436886d70042034c53982d1003a446c161800b08560284a548491185e022426a82f3042e34ac172917b09da3cd43ba8bc704464a12015c5cd0b8e1724368802100c2034c0c781990336125401582d114e60b0c21580a1054a41ac695959d295900ae03085c701a600ac16981571df638a2015c19b0332034c0a68ca50a5900862f7802b006e0174010858d0b220174365824515a607e4069405d8a220172010c047006e0184070858d005623ac01085110b221b2c569824500a20184069811107960f444cf88dd05b2076a01bc061004200ac01c8433018a00dc2c685910d9609145698293008e038447580d304ca0b3427d83cd113a0e7c08d40378dea085401b85f3002a56a201bc061007210cc010802b018a2b4c13b86e9052607cc173877d0ee61de43b0858d0b221b2c1228217118a0384475851101a600dc1fb8d0d02320f341cf8d331b6210a44c5810504ae09dc0838e1502771a847084107842e09dc09d87690d42136472a810682773dc4903835f0909046626a87bf2b52014430d843f03810316023803906a614442c886f50bb6059c0d282b72a9e166c2a785af10261c8c06281f3053639a4701912d1e31031601c83530a22059caa782b7077e1bd4023867311aa16442c680d3059e09dc35082cd100609341cf83c7042e08ec71d848c80570384030844b0caa264c16a81190cda1444015803906a61644634858d048a195433086f5018a2dc46d882470b362ce40f141198b221bd408c821526a217ca08cc58d0b22264c122865505aa19b422581191b62085415a41198caa1bd40ce80d281c31bd406988430442038408c86550339046607086f51086088428880d3023204ec01541198dea)))) (q (q (ReplayFast.packedGroup 6 0x17a0ffd1f1073e07fa10fc2cd0175087615f80ba841b0ce4106421591c656c20f5c6651dad070e133826504b23eac75584271e7d069e004834e82fb4a741c09150829b12047a240e7809a039c0e181a6829705346974119905651441bc90b2822714bc29c856b08e102e6136824901750286132833e80e30b3c05d40318172044c02f814b23ae02e40f5811300be052c050803102fa01c408c818f03ba47748bd877d09220dbc3b98183042a23320d9c1dd23ad044e05c80a1006207ac16581130cfa05f4038814102321b941b284130375052e050803102fa01c426d80b8814305f403881190142044c37281b3043a02ec05c83d5031e077406983ad03d621ac0a5818305760dbc8cc805e843b0b140d980a1022605f4038811900be02e40c781dd09ce45ec06983ad03d6060c1b741b381720284089817d00e206cc10d82bb0295086e39d81bb858a02ea0d9c17d00e223b402f40a18142034a0a8c4f10f520542050c68b0141068e8f480d282fb0b4408982c903d6046402f80b909c6475c8ee917b031e07743be80d306de22b43b9815f00610586a6887d8817702ec4fc40c9a296011c91e40bb82c227c405d80c902fa475c4fe4161836605841648211152502ee0b089fd09c602ec165821a817706ec4fe84e302c203244f881a318c602ea0d1c9fd019227c41688c63034506ce0fc82cb03f227f40d984e302c2086e1648aa2837727f424c849109c613540b08a0105a2037454c41b383fa00dc0b081b3059202ea0d9c0c913fa1bac0be81b7226643e41648a8082c327f4272821d0596086c4fe80c902c205f410f84e5036657ac37590f902b6555a0b0c21f13fa13940d980c902fa57ac3f4910302b605840dd421f93fa139415d821d93fa03240be91d713e1086e4ed821b042227c44fe81b3019205f427295eb0fe61dfc90889f123fa068a10dc2cb13fa06cc064817d09ca57ac3f9877f23ba27c2057c069015d08561cf82b8842704bc0434151875a47b491784f10d12054435c93488363380c007808682fb2f6c0be41838f6a06848f2416185d246520afc4a30f6a233419c81a1081a0c1c1f4410f8342336c14740c1911a009a01fc20f004d00ee0858eec804716fc6594021825e19d2007ce6900ce008c06082131d3604bc7aa803f06a2154418687870f06429c3c687251e9e003c0af8617008e3d4c78c880f0aa200fc2cf874d21a600ec40e93290bbe16cc2f081610042043a0afce9b007e3d542a8830d0f0e203c3c487d10f1a1c947ab8f190e9a434c40e932918d636b4250400f80ce008c182821301820d447aa800f0f42019c01183311d36154401f830d0f0645f47a690af0306343c0af843683073d5c74d85f529e9003e03380230662084c74d803f01820d447aa8551061a1e0c857800f030645f47a641839a2e057c6ea400f9d363d542a88f5119c232ac007858a82bf129c6398f48808301041e840c180ce008c0978f4f0362115422780c100824022060c067025e03040d8412f82be0e3c06983d1008214ac1c98dbd06a2060c7ae830b0f06429c10a821b025e00da10dce7103fa0cec7c6412f81a604bc1c7811100ae084437b8f048307057c5378057071e034c1e5833101160e240c781d7085a0eb40c183ed006e480c0d0852f0a760a2415e86f70db245ac5f3415f82be022c1c98d5b031e0d440af838f072636f406983d1008214ac045811d06161e1c40787830df6356c1dd838907a6085c2ef8f1106663dca10bcefd11ea3c620afc38f02be3d741c4839306a23e2c7b6855f0b0a30120afc15f042b10b401b80d3071e0f441e583ad03820b2c27d4213862a1012106d29d0979080625b9335221a14fc6e341ff87d600da08ac54f022907ee9589195044652da0fcc1fd006d07de107803683e74a7401b418d9c26178c70a400b80160632063c00b018d07a6005849a8133002c04c409b8016026a0f2c00b0951078e0058a4480ef002c03b41e1801608aa0eec00b0509076e005848283ab002c53441d38016275a0e8c00b05e9073600591be8397002c22941c5801632320e0c00b088106e600586da8353002c21e414f8016053a0cfc00b083d067600587b08337002c1c8419780160dd20c9c00b1fb1063e00581d082db002c0b6418b80160f220bbc00b2b0d05a60058cc282cf002c9db415f801649620aec00b1161055e00593c6829b002c109412980160fc208dc00b0b31046600581dc820f002c51240ef80162d42072c00b13d503860058be881b7002c53c40cb8016032a067c00b1561032600589fe818b002c538409f8016284a049c00b137501960058bf680c3002c032405b801628d2025c00b14f900e60058bfe806f002c10040338b6e1aca013c00b08b5008605880ad27e5007e61386748017034c005815f0072007c030958f00421bcc90082cf004e00cc149801d088a0b0cada80a10d3e1244179845109aa012c076803703aa074c14e404b81a6002c030958f00420074ada84d50de6028400f8033088a0bcc900821d05861144248869f0526009c167803902be4cfc0e98b15084a05da01bc06101a6002c010821d0de600cc1678445054a563c050920125da128c106801f0d3e007407583052b6a135417982c308a2124414980270072094c076877903aa1f1c0e98463167a103c59f403380c200845398860804f) (ReplayFast.packedGroup 6 0x1c697403581a20632014c1d50432100c00684910dde0144043843f0052135406980351c06477c0558039059a0a9201cc2d1218604dc14f80bb058233ac87083d11ad620aa01ac2cd061100a6908800d938e28cc001802902ba00c401a805b001a2fcc26c867d007600e420181b706a2023201dca330062000c014803500b6100c0db800d17e64ab43f387d50f4e124439f840d00762fac211803906460ce48b88a2a807728cc0188003005200d402d8403036e00345f992ad0fce1f548f8839f0e7e1e9c2339171015a2f92006c00d146600c40018029006a016c26b91330fce1f543d38403092240ec51b80391356083439f8a2b081a45c41918422801b28cc0188003005200d402d84d722661fb440d872b0fce1f543d38403036e05744e3815b207628dc01c8875041a28ac8b883dd1bbe492c87d800d0bd100d602d8a33006200a400189c70806034c01d8a37009e2fb4279903b007200d435c872714561e9c066915c809f28cc0148a370062100c0db815d09c6013c28d403b805228dc51980310076013e3f6872b006b000c5198035007100ee20191332456138c5554039a302289a01ac003207628cc0188403041a28ac2de8a2d09c60c045198031036e100c014815d0a361f9c3d389c7015e000c81d846506a20834515915d2496377c8b88c730afa429419a402980620b44519802900b626ac20186eb01a60074378922f059e0b0c5f680bb027e00ea014c2d11466029c16784a729524aa40148aab03aa0504375933f114d00a616780bb00b644cc3f49103252626aa001ca3300060b44a54803500aa13e40cd80b502a2029c065802901ea1bac1679189202602ea01ac00305a252a45198035019601eca2282cf05861fa405d81632206237c07a403580060b44a548a33006a271c01c805f09b6145c3f49103059e02ec09e929305861fb439587e70faa1e9c0a0805911722ef40ea8be505ae1a1490381450dd645c41eb804e80bf129c06788932b62127c20082c30fce01b40348aa525522aac3b587d5028a482420b8a0e807328cc00182d1006a00e40c484a729520b0c02f80cf154a1bac056868525520e7c656405f800628cc1688035007252a426d85170fce1fa43ea91031466136c16894a9059e0b0c05d929300b302b48808bbc807302cc0708aa90dd60b3c21d80bb02162f9201ac003003a1bc403a8a30800728dc01a8a31000600e44d5400d874601b40064039945a28cc0ae8003295200d476585190fce1f548f8839f0e7e00c401c87ed0e561e9c4e391cd082e016c43a90f9009e28bc51589df21420c8c19c8a2700be3562027d24b1b16377c8b883a3013a11b201cca3302ba000ca5480351d9614643f387d509f202d401c8403009e07fc014403989f2000c05a8a3302ba52a401a8ecb0a321f9c3ea803903fe0192001c0351466000c04884f900b2029e201805a80b30f4c0ae80cb009e00a41ef867d01ea029c0a385bf07ee14643f391090faa057c02c80fb0a1612bc8d388330312080a053c0290cfa0fac94e95b3073e0c8c02c80fb030e12bc0c081608123000c0ad8035146605744e38091009e00a41ef85150fce1f5406980a7019b0e7ca378004815b0fac25e40a78cfa0d448f7817f0119024651b803514663af401a8a31146605740018a33138e19f40db835102b60232006c00d25fd000e066805502b600d451989c7000605b41ef8ff72b62160c03787eb0fda127c3cc872b103602b41bf80d5095a5602001c0cd00aa056c01a8a3302ba271c28a87eb0fda1e643e5872b1036000c0328bf9005222f445f8583012206dc0378c0d015e0354a79849f1ab20dfc36085bb015a00f42c59235014e1c6c0958336800728cc0818055019a056c00180551ce1035603780d4800728cc0ae85150fda1cac3f387d50fd61e644e38003019600e4037867d21f6036407080ab031202c40568cad096603bc1cf85d707de0c8c1be837b0b021b542c584490d45000e519815d0a2a1fb440d87e70faa271c2c1958129e616f406b81cf038e013c00180910e3642bc70c870d1b72105407a40d78b0653cc2dc85bd0a2a1fb440d80b70fd61e64037849f06fe06240568cad246a430485140cd80aa056c01a8a3302ba271c08684c3148e05545e9867d011902462bf85ab0bcd02360028e710496148c0468091195900d65198035019a28dc06b807b01a613cc07a84e31ced035e01b8a33006a057406b81f2819b28dc01b8a33006a033427381a302ba13e48e58189068503360ad80d3006e47a408b4035806e068c01a94a903fa08842538a3302ba13e428e87e70f4e045c06689ab146e016c51591fb09ce11cc8b8839f0fe231cc6ef87710f3a285c3c8889f199e0f0496f411789f252a451989c7019601ec1aa81170b7a11cc0f493a0806b08842538a3302ba271c0ad803507ee073c0e380cb009e0b040b182d70cfe034c8f4800309f2045c38d851d0b7a11cc37d90af0fce53cc3fd85ab0b5231cc3d3857d0fea10741ed403582b600d4253815d00b607cc0db85bd251211cc7588c72844328cc0188221006d07ce0f980d283d303d4065857d009e16ac0fe90f50fd61d840e781e902c60afc44f80bb0446186c085825483d31dc430181e917c508860ae80d31b1607ce8f48a2a83d3186485e41d1870e07ca02ac1e900aa074202fc9c700de)) (q (ReplayFast.packedGroup 6 0xc62017c16f02ea0704023820711e633ac09b802e8073001c00d8dd1002d00be37080a502a60a6c6df402d80064bc405d80070ce647e4494863d02a62d5c146910f09264f3200bc01b002e000c16280170036000c12380490ea61954277825f0956128c0238595000e00dc0e881fd005e1b4410485d11dc2082c050861513ce234c761802d01fe129c0b48b8b062d00be00389930222034a00bc019008e4bc4064801b0b2a001c00b8037058a1bdc23091f9005e436407e4017800e00641cb804725e2006c2c78211007247e432095b306821bc400b853f00821b3c08781371d1206f40d540418422130410781a11b5e3b0c1e881691b763d2a00bc047007247e437895b304224bc42c78595000e28a4260820f002e06846d78ec3005a2e2c0b48dbb1fdd00e600c8007072e011c97880c90b1e2e045fe9125081100be34a80d28037034c023801b003200e416280370b820b3416792f10172163c2ca8007072e0f441e5802f0c820d0407181bd012a025c00b86e12b9900e602380b90446006c0038491059e0b140068037059a0f4415f83cb09aa0b648bd899314ce30fc1048076805f444c5c08369046a0e9a00dc047000e006c2488387094600bc05c843507a203ac26a8a67193a45ec006402f8176011c003819701724a7421a803701d6327200dc0d30032011c2ca8007072e02e497880c90176170469783d10796063c25c8695075a0f8c07c823f026900660698007079600640698007008100662ca80470716034c097801b000e014c00c80b88037075c94e8461006d00660b38ae31a9a212a009c03103aa299c53592151365001e00c83830af2001c16282cf059a00dc94e94a9001a0c140c78005005d001e003801b008e0064003858f071a0e0c2ab8313009a0c1405d803900b2004c0448c01236603cc16881c108fa2d5c94e814e80b302e401f846104220bbc17881d70351013618280470032001c05d803907060aec01f402f83a61bb401889cd13aa276439792150131001e1768019001a0c14026800503a61bb41c184bd253a07f432b858f0526155c9648579000e4e3c6f18e710eea1dec3b5881b0bd616dc2de85b90d96081409c8b35063a09140da8b09165e48246f4802f165901361768019070600fe01b929d031d00be8fe877d0ee61cf4274867d0f7e49cc22685048033011c02c804d033a4b24182803f00c6019405d82cd037a00bc02680630c3e00fc05c830500ca02ec0e582bf00321b1c9798f8700a206e4243402f805e40f40cc89a3185901960ee803880330064026806325e248f42ab81a505c2169a00cc61f009a018c032803f0aae01a484f801911aa514a034c04d25920674017903d02664b646164065809a018c978861f017200fc0ce855701760194017903d034204cc96c83ed02950196873830f113a427c00c823d0582031c0184063807e013430f92c900c602ec03281b91b190196334855702361e5484f80190c91018e02c82930aae013414f81e102360674182802703ca083c0d08005216e347cabd403f809a019403181e10aae046c026819d00a242dc0d0803e80c7013430f80b9247a4bc40318a470de20b3c1619125147d018e0f180590c3e289c376803109860bac3bd881b0eee20a42bc869b00c602ec0ee8a43016e1b9c51e40638172088c0314065a5920674026805900ca00340dc829303c615e4013803127324a7451d4065877e2722031c2cd057e01fa02cc04d0aae011c02c405f875636ba026c66100c639f40ce866100be091c30f866d01720afc33780631d5e4b2483a8e171e2a3cb47cc81bf009a023c17d80e915b61c0438f912d1aed018e02f861f033a19b433080b9057e19bc30f805f048e067496480631c2a39ec7898ead1e563e5c04782fb089a2b9a031c6612592155c0328def00c63832032c54f0c3e19b40328e691cba415c73940658a9e4b2430f90750cda198402f8247033a019474d822d1d2a3a5c752804d00d23aa46ce86a124aa4d92034d2c920ea4be41e38ea300da3a82032c54f00ca01a47a68f231f263c2c97c83c703ce01347c28f7b00db061454583f319cd01a617d844d01d201a482b8f01009a3ebc68c40699dfa3c9c56d92f9078e3092032c54f0d4205941d2840b1e45017e2ab811b0cda187c33080b90a76159402f82b11325017e2b38191045d0166176817708c1005e00b803680ab00c450a8a11013e48544d44003a3661e848d98003070231a429780bf008a0f3493f84ab1339013e78d8f631ece1b4c73540038112015433293b3009e04bc05d84910382084433682a50cd619642ea800319d6016c105825a8007000ca06888d0062063c02c809a80b7257c675405980060a4ca0690df187a186c0a14055809e022409791b302ea07043d08305071a0114003899d253a081c0ed404f8112013c600929901e2473a027c0bb010e056c8d9804f00aa19b471e81e3112a0a4c248810505920b440e08003148e07f49c787790ec2095c04383e700b239dc3508e7a80b3016479586a11e4d01660478de90a46167c7b34055809e46cc043805916da062c168889502b602ec5238055058223440a68b570566148c7aa808f0d423f1202cc08705a2013c05d8e3d148e01547018f570c3610fa02ac2c919f9013e8d98087008e19941648e3d19fa021c70183d1069100ee03780308073) (q (ReplayFast.packedGroup 6 0x7da018cdfd06f23c32015c0090526078c01584910062289c2da8a428057002401f802900561354026402b8f420b44123804b11ba4ccc0b7804518023be4741956d1bae133c015404b860a0b4452382471316012c02d86530ab214d4024848b024e0f3409680511a06052202dc06d00de32ec21f402b80a200aa025c1dd1f1900fe0148247011200a4123803f003201647098df70b06073201fc0090052091c1db8eab1d5a0edc0f185e31d4500d670a8fa906f23e7a004c2ed00220bb401482470012000c248805d052600fc1cc832301a60b441e883cb0cca19ac279855b094600d4668835718be1834075805b28a900d626a83f7031e08046188034807f00a41238009000641d42488351060a0e0400286651cfe128c01f804a80b70754533849d08060b1c076404baa0e3c247058f8d1f1651547b68f8f0ac2318421a807310023e146bb874504ea07545338215119500161238003006e199400c804b03fa0014a15882b137a5534139404f831e293201ac1d514ce57ac42080790fcd00b60278f6880130e7402e8029048e034c189831105a20e6c0048c0119fe4ccc09180f11bae00b464c865f0ca618cc1a7883507c20f940b883cc805b091c60083130246375c99988dd062255b430a91b3079a39341ab8d9480130e6c069805d0052091c02d82d106220c4c01680490cbe4eac3198835006a0f1c02f817302f20024b008036806b0f344c5819307c20182016d07506a201ac5268063006a055c016818e806b00d4018406180c20a9202dc05d0052091c01b82a503fa081c321827904fe016c65280690cbe019a02ec05d003203040c7950680ef091c1398ed3137a50ac03b8c210d361e0c16990a7104901e63d380f522e22f9203bced3137a52bca15406b80f239d2031c06b1ce90176014806300ba0bb4123800b006e0a94103828104fe0bcc359866b188501760148c8f05da002c0318029048e4e2c02e81ad0739017601b81fd00ba00a2031c2ed0052091c0318003006e0a940fe82790cca01764de882b2856017413940638052091c14982ed001a094c3bc876101ba018c082825104ae088c30b956d197e369407940638052091c17680dd006e081c0fe800b1a1a09e4321827f00d2197c0314069937a01a413989bd28560176aa69454805300a410982ed00ba006203ace791c263aac7888f3f01ce3dfa034d0751c2e37dc6f78e0100d23842037c13b1c2d01b675786a11d5101a622f811480bb00dc0fe800d005202ec149825904ca099c16782cd03d6094c3bc874900d201b40e49531292e25ec62a8c3d0b3e4fd42fc87510e9e429c39188171016188406f8305000a44b402e406d801a124414981ef007626b4523944b148501a614980bb059a0034129877d0f5a099483a8029059e07ac01b81fd09220a7c0349531292e25ec4468233011e4fd425387510fe210bc39180a322ba318c52e4069806e42040348398805300a400c406b9f062a1a014c08b01760964132826700520b1476b81fd001a41d403d806b00ea0db4042806f00da01dc047842f0b3e4fd46f48751214e1c8c3c587d31016028c6109373242a12847b04075817609641328267005207f403d8293059a0b1400682530ef21d2403a407b9bde385c7078e151c2638046fb92fd1bfd01d60358293060a01d403680772a9a001203bcf251e5a3a5c98e8f1680eb3ea40f88f2903925534526406f83863d92036cf9f1e82047c756406b9cba39f47338e79263a39d2034c30517fa0192033c559024e3542032c18f0009018e17682f31885018691680c31ca5016601d80188067078c1e8929d02f604a402c80330bd50166169889f148e078c1e5929d073e09c48ae8ab723e2303a02bc18f03d9014e0ea80a914cd013651381b31485012e176800b068e3282024c01d1ad5006e01b804d0072006402482a3003602ea024c0190596012c024802f002e077200dc2cb00960314150809f25221d943f78157003611d40ea404d809a07740c780d3005a009c00b404d806e0b2c024804a807b084401c4019809a00f44e4800d13aa00c40e9806b13b248544d2801918c500f600681d30062275420194d723ae124426a80dd13aa074c0188403001a475c2b989d8805f0b2402c82c505961bdc043812f0cea373441a8d1d0dee021c09786770c6a0d44162821100ae014c10b808f0776167c01c8067017636f408e803d0a46313461084bb213600bc0d780b101b21e0c2df86e50e4e429c12e40578dee015c1098cca80b30b1415d82cb0dee0844177952908d6056402c81a900c2325408981de80c31944399952a80b354a417180f6805f0aec043821100720b2c37b812f001e00bc64a86750cee0a5c030816b0c2e18d405e80830b7e1bac27388a8805f003c097802f058a325416580bb057601640e9840313a9016614b8a031422027c6d68a1480a70bb46c2404d8596074c01889d508060aec162812080930aec16282c9020e02ec39d8092808319fc0fd8617229100e601b82cb13da0394018803713d2100c16489a704360aec4ee402d8946060c1d8802c805f0bb400b402d86720e540eb8b5b062604c2014c2c5006d006e0db8030803312640144017800e16542c780470032006c00b82d1038205ec16482cd0582003405d800301924bc401686c700724ccc017888d041e03f40b4810f06b6) (ReplayFast.packedGroup 5 0xe00f416580010592000c0028019010e00bc15d8579008e062c004803b003626b452381090046290a004c10111ad001e0008005002a06c47aa81f9001500160dd800d00e20004001821d043e52a400281e3148e47843be87750eee1cf43b588292952078c4d68a19147a13a401340058032000c043803b03ba382a000c00100060bb4004931f0032195c0fc800d000e15e41498005020a093c17287790efa1dec3a487610ee61eb440d81f503e2094402c83490392088c0f1801f1aa61bb49cb8028800b0004176800d008e19b4003857905260214002874b0ef6101c1724005810a0064001800480130004001801905da0034023866d000e15e4149821f001e094c04287790e92001621f81f48007001400b82ed002200240078003000a001c3318895020a0a4c2bc835103f200341f3801d02b605bc0bd82c102ea004c00c826f0b1e0fdc01682e506161de43c187870e921d843a2880f03e2095c0ec81c9003e00940d38f751ee24d9478e401d8d3e002600280070012087c0ad8663052615e4009866d010a007413c80c1038900764de8ed304e62074a154009800a198c003866d010a0494149801d0af20d440108077263e09e4004401d801a001433180070cda021400c82930af2094c3bc801d0e9207c40e48009803e0712002c009000a00bc00c401b8036036a014c247006600e200dc1fd0035009e02080ba8007091c0014025848e0652010c1fd004d007e4468038803b07f40cf80ba8027091c686400f84ca02ea002c0050002003c00980bb002b003414d801880270014097801304d6007a009c005059a0b3c0978001001e00841308015001a00641988299002601541a290cd269100560008005025e3734021843908f607da002c00500020b3c00a801d010100160028001001a006414d80159c063d4c7aa8f191cd201f47a585490309002e78c84431cd1001605d8001006e0b3400c9529040e001400580f702fa1e6c1cc830500c9002e3188629003254a416680f706d21e6c1cd40058cea03dc0be80568003002461782ed0056363c00086650052091c0018491005600fc0048293060a129402982c1001600146bb80c10251002e123800321c211dca2c4001805600fc0048029006a091c1b68025008a0b440008015009606b472d85350092002ca5383c707a601d4018804d1c1e3df41318f86809b0dcc1bc8e0a8097091c1b68025008a046488880c1009d011646e933318d2011460088d90a5e0cb41a64015804a0db416882471566262c025865f0ab2489c64c8d07009200541b5834c8097009480681192222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35857 : (runProg 6 (evenMask 217) (s35857,get4 s35857 0) p35857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h112 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7680 u118 118),(R u1 Z3 1)⟩,⟨(R Z1151 u24 24),(R (R Z4978 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2049,(R Z5753 u38 38),Z2049,Z2049⟩,⟨Z2935,(R (R Z6751 u18 18) u82 82),Z2935,Z2935⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4094 u12 12) u76 76) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1376,(R Z5059 u84 84),Z1376,Z1376⟩,⟨Z2229,(R Z5859 u112 112),Z2229,Z2229⟩,⟨(R u63 Z3136 63),(R Z6923 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4741 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5240 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6146,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3321,(R (R Z7176 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z727 15),(R Z4873 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1846,Z5548,Z1846,Z1846⟩,⟨Z2663,(R Z6486 u118 118),Z2663,Z2663⟩,⟨Z3620,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3832,(R Z7757 u118 118),(R u65 Z25 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4996 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2102,(R Z5775 u112 112),Z2102,Z2102⟩,⟨(R Z2989 u60 60),(R Z6822 u104 104),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4218 u38 38) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u124 Z1427 124),(R Z5111 u112 112),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5962 u18 18) u82 82),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3194,(R (R Z7045 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4765,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1763 u106 106),(R Z5274 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2511 49),(R (R Z6182 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,(R (R (R (R Z7195 u18 18) u82 82) u85 85) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z751 79),(R Z4900 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z5580,Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6576 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R (R Z7286 u18 18) u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7787,(R u65 Z63 65)⟩,⟨Z1285,(R (R Z5016 u12 12) u76 76),Z1285,Z1285⟩,⟨Z2140,(R Z5804 u38 38),Z2140,Z2140⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6864 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4538 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5158 u38 38) u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2331,Z6028,Z2331,Z2331⟩,⟨(R u63 Z3241 63),Z7113,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4818,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,(R Z5306 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2536 113),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,Z5664,Z1920,Z1920⟩,⟨(R u63 Z2820 63),Z6628,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3703,(R Z7429 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u112 112),Z7836,(R u65 Z129 65)⟩,⟨(R u94 Z1321 94),(R (R Z5035 u12 12) u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2156,Z5831,Z2156,Z2156⟩,⟨(R u124 Z3111 124),(R Z6897 u70 70),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4654 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5186,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2358,(R Z6084 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z7158,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,Z4851,Z682,Z682⟩,⟨Z1826,(R Z5495 u112 112),Z1826,Z1826⟩,⟨(R u49 Z2598 49),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R (R Z7252 u18 18) u82 82),Z3566,Z3566⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4956 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R (R Z5721 u38 38) u112 112),Z2015,Z2015⟩,⟨Z2870,Z6679,Z2870,Z2870⟩,⟨Z3745,Z7655,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,Z7684,(R u1 Z7 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z4982 u12 12) u38 38) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2053 u38 38),(R Z5758 u38 38),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4110 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1388,(R Z5065 u84 84),Z1388,Z1388⟩,⟨Z2237,(R Z5870 u112 112),Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R Z6977 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z466,(R (R Z4745 u12 12) u76 76),Z466,Z466⟩,⟨(R Z1734 u38 38),(R Z5250 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6152,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R Z4879 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1853,(R (R Z5555 u38 38) u112 112),Z1853,Z1853⟩,⟨(R Z2671 u60 60),Z6539,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3637,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R Z7761 u118 118),(R u65 Z29 65)⟩,⟨Z1259,(R (R (R Z5003 u12 12) u38 38) u76 76),Z1259,Z1259⟩,⟨Z2109,(R Z5785 u112 112),Z2109,Z2109⟩,⟨(R u124 Z2995 124),Z6826,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4242 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1464,Z5140,Z1464,Z1464⟩,⟨Z2300,Z5991,Z2300,Z2300⟩,⟨Z3209,(R (R Z7049 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨Z512,(R (R Z4775 u38 38) u84 84),Z512,Z512⟩,⟨Z1782,(R (R Z5282 u38 38) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2520 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3393,(R (R (R Z7199 u18 18) u82 82) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4908 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),Z5588,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,Z6587,Z2755,Z2755⟩,⟨Z3683,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7799 u104 104),Z88⟩,⟨Z1291,(R (R (R Z5021 u12 12) u38 38) u76 76),Z1291,Z1291⟩,⟨Z2144,(R (R Z5811 u38 38) u112 112),Z2144,Z2144⟩,⟨(R u127 Z3061 127),Z6869,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4554 u38 38),Z349,Z349⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5164 u38 38),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2341,(R (R (R Z6035 u18 18) u70 70) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R Z7130 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4823,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,(R Z5436 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2542 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R (R Z7230 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z917,(R (R (R Z4927 u12 12) u76 76) u84 84),Z917,Z917⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5694 u112 112),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3718,(R Z7479 u85 85),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z147,(R (R (R Z4054 u12 12) u76 76) u84 84),Z7845,Z147⟩,⟨Z1330,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1330,Z1330⟩,⟨Z2192,(R Z5838 u106 106),Z2192,Z2192⟩,⟨(R u124 Z3115 124),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4678 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1629 u30 30),(R Z5208 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2367,(R (R Z6102 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7162,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4855 u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3586,(R (R Z7256 u18 18) u82 82),Z3586,Z3586⟩⟩,⟨⟨Z979,(R (R (R Z4962 u12 12) u76 76) u112 112),Z979,Z979⟩,⟨(R Z2025 u104 104),Z5729,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2883 u24 24),(R Z6695 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3759,(R Z7665 u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,Z7738,(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z4987 u12 12) u76 76) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2086,(R Z5764 u112 112),Z2086,Z2086⟩,⟨(R u113 Z2956 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4146,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1393,(R Z5072 u84 84),Z1393,Z1393⟩,⟨Z2242,Z5931,Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z7026 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4750 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1750,(R Z5260 u84 84),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R (R Z7185 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4885 u106 106) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,Z5563,Z1860,Z1860⟩,⟨(R u124 Z2684 124),Z6551,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3644,(R (R Z7278 u18 18) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7767,(R u65 Z34 65)⟩,⟨Z1265,(R (R Z5007 u12 12) u76 76),Z1265,Z1265⟩,⟨(R Z2130 u106 106),(R Z5793 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3006 124),Z6843,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4406 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1480 94),Z5145,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2317,(R Z6004 u104 104),Z2317,Z2317⟩,⟨(R u94 Z3216 94),Z7058,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4781 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1787,(R (R Z5288 u84 84) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2526 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R Z7217 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4913 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R (R Z5618 u38 38) u106 106),Z1901,Z1901⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6596 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3689,(R Z7336 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3979,(R Z7823 u104 104),(R u1 Z104 1)⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R (R (R Z5025 u12 12) u38 38) u76 76) u112 112),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2148,(R Z5818 u106 106),Z2148,Z2148⟩,⟨(R u124 Z3100 124),Z6874,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z366,(R (R Z4593 u38 38) u106 106),Z366,Z366⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5172 u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2345,(R Z6064 u70 70),Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7134,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4834 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,Z5461,Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R (R Z6218 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,(R (R Z7234 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨Z926,(R (R (R Z4931 u12 12) u76 76) u84 84),Z926,Z926⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5710 u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,Z7643,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4070 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1343,(R (R Z5044 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2211,(R (R Z5843 u106 106) u112 112),Z2211,Z2211⟩,⟨(R u124 Z3119 124),(R (R (R (R Z6910 u18 18) u70 70) u82 82) u104 104),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4707,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5218 u84 84) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2382,Z6120,Z2382,Z2382⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7167,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z704,Z4860,Z704,Z704⟩,⟨Z1834,Z5536,Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R (R Z7261 u18 18) u82 82),Z3596,Z3596⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z4968 u12 12) u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2035,(R Z5735 u106 106),Z2035,Z2035⟩,⟨(R u88 Z2903 88),(R Z6719 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3763,(R Z7670 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R (R Z7752 u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R u88 Z1218 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2093,(R Z5769 u106 106),Z2093,Z2093⟩,⟨Z2971,Z6767,Z2971,Z2971⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4170,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1399,Z5105,Z1399,Z1399⟩,⟨Z2253,(R Z5955 u70 70),Z2253,Z2253⟩,⟨Z3175,(R (R Z7040 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z491,Z4758,Z491,Z491⟩,⟨(R Z1759 u106 106),(R (R Z5268 u38 38) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2477,(R (R Z6172 u18 18) u82 82),Z2477,Z2477⟩,⟨Z3359,(R (R (R Z7190 u18 18) u82 82) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R Z4894 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1867 u104 104),(R Z5569 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2696 u84 84),Z6559,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3654,(R (R Z7282 u18 18) u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7778 u104 104),(R u1 Z39 1)⟩,⟨Z1274,(R (R (R Z5012 u12 12) u38 38) u76 76),Z1274,Z1274⟩,⟨Z2135,(R (R Z5799 u38 38) u106 106),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6851,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4525 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1527 94),(R Z5150 u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2327,Z6015,Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R Z7079 u85 85),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4804 u38 38),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1796,(R (R Z5295 u84 84) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2530 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R (R Z7221 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4917 u12 12) u76 76) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,(R Z5639 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6616,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3694,(R Z7379 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R (R Z7830 u104 104) u118 118),(R u65 Z118 65)⟩,⟨(R u94 Z1315 94),(R (R Z5030 u12 12) u76 76),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2152,(R Z5824 u112 112),Z2152,Z2152⟩,⟨(R u124 Z3107 124),Z6880,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4622 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2351,(R (R Z6076 u70 70) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3258 127),(R Z7153 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4839,Z669,Z669⟩,⟨Z1822,Z5487,Z1822,Z1822⟩,⟨(R u113 Z2575 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R (R Z7248 u18 18) u82 82),Z3542,Z3542⟩⟩,⟨⟨Z943,(R (R (R Z4936 u12 12) u76 76) u84 84),Z943,Z943⟩,⟨Z1990,Z5716,Z1990,Z1990⟩,⟨Z2855,(R Z6668 u118 118),Z2855,Z2855⟩,⟨Z3737,Z7648,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4082 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1369,(R (R (R Z5051 u12 12) u76 76) u112 112),Z1369,Z1369⟩,⟨Z2218,(R (R Z5849 u106 106) u112 112),Z2218,Z2218⟩,⟨(R u124 Z3123 124),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5227 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6135,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z713 94),Z4867,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1838,Z5541,Z1838,Z1838⟩,⟨Z2647,Z6439,Z2647,Z2647⟩,⟨Z3616,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z4972 u12 12) u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z5746,Z2039,Z2039⟩,⟨(R u49 Z2921 49),Z6742,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3769,(R Z7676 u118 118),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,Z7681,(R u1 Z4 1)⟩,⟨(R Z1153 u24 24),(R (R Z4979 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2050,(R (R Z5754 u38 38) u106 106),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4098 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1381,(R Z5062 u84 84),Z1381,Z1381⟩,⟨Z2230,(R Z5863 u112 112),Z2230,Z2230⟩,⟨(R u63 Z3137 63),(R Z6972 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R (R (R Z4742 u12 12) u38 38) u76 76),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5243 u84 84) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6147,Z2401,Z2401⟩,⟨Z3323,(R (R Z7178 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z728 15),(R Z4876 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1847,Z5550,Z1847,Z1847⟩,⟨Z2666,Z6490,Z2666,Z2666⟩,⟨Z3632,(R (R Z7271 u18 18) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,Z7758,(R u65 Z26 65)⟩,⟨Z1235,(R (R (R Z4998 u12 12) u76 76) u112 112),Z1235,Z1235⟩,⟨Z2104,(R Z5779 u112 112),Z2104,Z2104⟩,⟨Z2990,Z6823,Z2990,Z2990⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4222 u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u124 Z1433 124),Z5114,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u124 Z2276 124),(R (R Z5963 u18 18) u82 82),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3198,(R (R (R Z7046 u18 18) u82 82) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4770 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1765,(R (R Z5277 u38 38) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2514 49),(R (R Z6183 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R (R (R Z7196 u18 18) u82 82) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),Z4902,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R Z5581 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6580,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R (R Z7287 u18 18) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7788,(R u65 Z65 65)⟩,⟨Z1286,(R (R (R Z5017 u12 12) u76 76) u112 112),Z1286,Z1286⟩,⟨Z2141,(R (R Z5807 u38 38) u112 112),Z2141,Z2141⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6865 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4542,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5160 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2338,(R Z6031 u70 70),Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7114,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4819 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1808,(R (R Z5307 u84 84) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R Z7226 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,(R Z5668 u112 112),Z1922,Z1922⟩,⟨(R u63 Z2824 63),(R Z6632 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3704,(R (R Z7432 u85 85) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,Z7839,(R u65 Z130 65)⟩,⟨Z1324,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1324,Z1324⟩,⟨Z2158,(R Z5832 u112 112),Z2158,Z2158⟩,⟨(R u124 Z3112 124),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z406,(R (R Z4658 u106 106) u112 112),Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5187 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2360,(R Z6087 u70 70),Z2360,Z2360⟩,⟨Z3264,Z7159,Z3264,Z3264⟩⟩,⟨⟨Z686,(R Z4852 u106 106),Z686,Z686⟩,⟨Z1827,(R Z5514 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2610 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z7253 u18 18) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4957 u12 12) u38 38) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,(R Z5722 u38 38),Z2016,Z2016⟩,⟨Z2871,(R Z6683 u118 118),Z2871,Z2871⟩,⟨Z3746,Z7657,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R Z7685 u118 118),(R u1 Z8 1)⟩,⟨(R u88 Z1165 88),(R (R Z4983 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2054 u38 38),(R Z5760 u38 38),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2952 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R (R Z4118 u12 12) u76 76),Z194,Z194⟩,⟨Z1389,(R (R Z5066 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2238,(R (R Z5886 u18 18) u82 82),Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R Z6979 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,(R (R Z4746 u12 12) u76 76),Z478,Z478⟩,⟨(R Z1735 u38 38),(R (R Z5254 u84 84) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6155,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R (R Z7182 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4880,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1854,(R Z5558 u38 38),Z1854,Z1854⟩,⟨(R Z2673 u60 60),Z6540,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3639,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,Z7762,(R u65 Z30 65)⟩,⟨Z1261,(R (R Z5004 u12 12) u76 76),Z1261,Z1261⟩,⟨Z2121,(R (R Z5789 u38 38) u106 106),Z2121,Z2121⟩,⟨Z2998,(R Z6827 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z300,Z4377,Z300,Z300⟩,⟨(R Z1470 u30 30),(R Z5141 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2303,Z5992,Z2303,Z2303⟩,⟨(R u94 Z3210 94),(R (R Z7050 u18 18) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4776 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1783,(R (R Z5284 u38 38) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2522 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3395,(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4910 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5598,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,Z6588,Z2764,Z2764⟩,⟨Z3684,(R (R Z7291 u18 18) u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,Z7808,(R u1 Z90 1)⟩,⟨Z1292,(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106),Z1292,Z1292⟩,⟨Z2145,(R (R Z5813 u38 38) u112 112),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4561 u106 106),Z353,Z353⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5165 u106 106),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2342,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7131,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4825,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,Z5444,Z1814,Z1814⟩,⟨(R u49 Z2543 49),(R (R Z6214 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3512,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3512,Z3512⟩⟩,⟨⟨Z922,(R (R (R (R Z4928 u12 12) u38 38) u76 76) u84 84),Z922,Z922⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5698 u112 112),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6652 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R Z7483 u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4062 u12 12) u76 76),(R Z7848 u118 118),Z148⟩,⟨(R u94 Z1333 94),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2193,(R (R Z5839 u106 106) u112 112),Z2193,Z2193⟩,⟨(R u124 Z3116 124),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4680 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5211 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2369 u38 38),(R (R Z6103 u18 18) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3272 63),Z7163,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4856,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1831,(R Z5533 u38 38),Z1831,Z1831⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R (R Z7257 u18 18) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z980,(R (R Z4963 u12 12) u76 76),Z980,Z980⟩,⟨(R Z2027 u104 104),(R Z5732 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2884 u24 24),(R Z6696 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3760,(R Z7667 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R Z7748 u104 104),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4988 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2087,Z5765,Z2087,Z2087⟩,⟨(R u113 Z2958 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨Z2243,Z5935,Z2243,Z2243⟩,⟨(R u127 Z3164 127),(R Z7033 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4751 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1751,(R (R Z5261 u84 84) u106 106),Z1751,Z1751⟩,⟨Z2465,Z6168,Z2465,Z2465⟩,⟨Z3353,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),(R Z4886 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1864,Z5565,Z1864,Z1864⟩,⟨Z2685,Z6552,Z2685,Z2685⟩,⟨Z3645,(R (R Z7279 u18 18) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7769 u104 104),Z35⟩,⟨Z1268,(R (R (R Z5008 u12 12) u76 76) u112 112),Z1268,Z1268⟩,⟨(R Z2131 u106 106),(R (R Z5796 u38 38) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),Z6845,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4442 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1483 94),Z5147,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2318,Z6007,Z2318,Z2318⟩,⟨(R u94 Z3219 94),Z7063,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4783 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R Z5289 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2527 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3413,(R (R Z7218 u18 18) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1905,(R Z5625 u106 106),Z1905,Z1905⟩,⟨(R (R Z2778 u22 22) u38 38),Z6600,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,Z7339,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u84 84),(R Z7824 u104 104),(R u65 Z115 65)⟩,⟨(R Z1311 u30 30),(R (R (R Z5026 u12 12) u38 38) u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2149,(R (R Z5819 u106 106) u112 112),Z2149,Z2149⟩,⟨(R u124 Z3101 124),Z6875,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z368,(R Z4601 u38 38),Z368,Z368⟩,⟨(R u94 Z1549 94),(R Z5173 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2347,(R Z6067 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7135 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4835,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1819,(R Z5469 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2549 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R (R Z7235 u18 18) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z937,(R (R (R Z4932 u12 12) u76 76) u84 84),Z937,Z937⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6660,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3730,(R Z7645 u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4074 u12 12) u76 76),Z164,Z164⟩,⟨Z1357,(R (R Z5046 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2212,(R Z5844 u106 106),Z2212,Z2212⟩,⟨(R u124 Z3120 124),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4710 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1649 88),(R Z5222 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2383,Z6124,Z2383,Z2383⟩,⟨(R u127 Z3292 127),(R Z7168 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4863,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2635 113),(R Z6424 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R Z7262 u18 18) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4969 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2036,(R Z5737 u106 106),Z2036,Z2036⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6726 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3764,(R (R Z7671 u104 104) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7753 u104 104),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z4993 u12 12) u38 38) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2095,(R (R Z5770 u106 106) u112 112),Z2095,Z2095⟩,⟨Z2984,(R Z6781 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z249,(R Z4174 u112 112),Z249,Z249⟩,⟨Z1405,Z5107,Z1405,Z1405⟩,⟨(R Z2263 u60 60),(R Z5956 u70 70),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3177,(R (R Z7041 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z502,(R Z4761 u106 106),Z502,Z502⟩,⟨(R Z1760 u106 106),(R Z5269 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2478,(R (R (R Z6174 u18 18) u82 82) u85 85),Z2478,Z2478⟩,⟨Z3372,(R (R (R Z7192 u18 18) u82 82) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),Z4895,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1869 u104 104),(R Z5571 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2700,(R Z6563 u118 118),Z2700,Z2700⟩,⟨Z3661,(R (R Z7283 u18 18) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7779 u104 104),(R u1 Z40 1)⟩,⟨Z1277,(R (R Z5013 u12 12) u76 76),Z1277,Z1277⟩,⟨Z2137,(R (R Z5801 u38 38) u106 106),Z2137,Z2137⟩,⟨(R u63 Z3037 63),Z6852,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4526 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5153 u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2328,Z6019,Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R Z7100 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,Z4814,Z618,Z618⟩,⟨Z1797,(R (R Z5297 u84 84) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2531 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R (R Z7222 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4918 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R Z5654 u38 38),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6619,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,Z7388,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R (R Z7832 u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z1317,(R (R Z5031 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2153,Z5825,Z2153,Z2153⟩,⟨(R u124 Z3108 124),(R Z6881 u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4634 u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2352,(R Z6079 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R Z7154 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R Z4842 u106 106),Z671,Z671⟩,⟨Z1823,(R Z5488 u106 106),Z1823,Z1823⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6224 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3553,(R (R Z7249 u18 18) u82 82),Z3553,Z3553⟩⟩,⟨⟨Z961,(R (R Z4952 u12 12) u76 76),Z961,Z961⟩,⟨Z1998,(R Z5717 u38 38),Z1998,Z1998⟩,⟨Z2859,Z6672,Z2859,Z2859⟩,⟨Z3738,Z7649,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z174,(R (R (R Z4086 u12 12) u38 38) u76 76),Z174,Z174⟩,⟨Z1370,(R (R (R Z5053 u12 12) u76 76) u112 112),Z1370,Z1370⟩,⟨Z2219,(R Z5851 u106 106),Z2219,Z2219⟩,⟨Z3124,(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4737 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5228 u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6136,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3318,(R Z7172 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z716 94),(R Z4868 u38 38),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1840,Z5543,Z1840,Z1840⟩,⟨Z2653,(R Z6444 u118 118),Z2653,Z2653⟩,⟨Z3617,(R (R Z7266 u18 18) u82 82),Z3617,Z3617⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z4973 u12 12) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,(R Z5747 u112 112),Z2040,Z2040⟩,⟨(R u49 Z2926 49),Z6744,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3771,Z7677,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,Z7682,(R u1 Z5 1)⟩,⟨(R Z1154 u24 24),(R (R Z4980 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2051 u38 38),(R Z5756 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4100 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1382,(R Z5063 u84 84),Z1382,Z1382⟩,⟨Z2231,(R Z5865 u112 112),Z2231,Z2231⟩,⟨(R u63 Z3140 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R (R Z4743 u12 12) u76 76),Z459,Z459⟩,⟨Z1712,(R Z5247 u84 84),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R (R Z7179 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),Z4877,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1848,(R (R Z5552 u38 38) u106 106),Z1848,Z1848⟩,⟨(R Z2668 u60 60),Z6535,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3633,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3842,Z7759,(R u65 Z27 65)⟩,⟨Z1236,(R (R Z4999 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2107,Z5782,Z2107,Z2107⟩,⟨(R Z2991 u60 60),Z6824,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4226 u84 84) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5127,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5964 u18 18) u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3200 u30 30),(R (R Z7047 u18 18) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4773 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1770,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2518 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R (R (R Z7197 u18 18) u82 82) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R Z5583 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6583,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7789 u118 118),(R u65 Z70 65)⟩,⟨Z1287,(R (R Z5018 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2142,(R Z5808 u38 38),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6866 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4550,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5161 u38 38) u112 112),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2339,(R Z6032 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7115,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4821,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,(R (R Z5309 u84 84) u112 112),Z1809,Z1809⟩,⟨(R u113 Z2540 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R (R Z7228 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z5680 u106 106),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6636 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3706,(R Z7433 u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,Z4046,Z7841,Z139⟩,⟨(R u94 Z1326 94),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2189,(R Z5834 u112 112),Z2189,Z2189⟩,⟨(R u124 Z3113 124),(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4660 u106 106) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5189 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2361,(R (R Z6095 u70 70) u118 118),Z2361,Z2361⟩,⟨(R u63 Z3266 63),Z7160,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,Z4853,Z689,Z689⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨(R u113 Z2621 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,(R (R Z7254 u18 18) u82 82),Z3578,Z3578⟩⟩,⟨⟨Z969,(R (R (R Z4959 u12 12) u76 76) u106 106),Z969,Z969⟩,⟨Z2022,(R Z5725 u106 106),Z2022,Z2022⟩,⟨(R Z2881 u24 24),(R Z6684 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3756,(R Z7658 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R Z7734 u104 104),(R u1 Z9 1)⟩,⟨Z1174,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1174,Z1174⟩,⟨Z2083,(R Z5761 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4122 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1390,(R Z5068 u84 84),Z1390,Z1390⟩,⟨Z2240,Z5915,Z2240,Z2240⟩,⟨(R u127 Z3154 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4747 u12 12) u76 76) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1736,(R Z5258 u84 84),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6156,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R (R Z7183 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),Z4882,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1858,(R Z5559 u106 106),Z1858,Z1858⟩,⟨(R u124 Z2678 124),Z6547,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3641,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,Z7763,(R u65 Z31 65)⟩,⟨Z1262,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1262,Z1262⟩,⟨Z2122,(R Z5791 u38 38),Z2122,Z2122⟩,⟨(R u124 Z3002 124),Z6839,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4378,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1471 u30 30),Z5143,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2304,Z5995,Z2304,Z2304⟩,⟨(R u94 Z3213 94),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4777 u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1785,(R (R Z5285 u84 84) u106 106),Z1785,Z1785⟩,⟨(R u49 Z2524 49),(R (R Z6194 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R (R (R Z7201 u18 18) u82 82) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z758,(R (R Z4911 u12 12) u76 76),Z758,Z758⟩,⟨Z1899,(R Z5601 u106 106),Z1899,Z1899⟩,⟨(R Z2774 u38 38),Z6591,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3686,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3974 u12 12) u76 76),(R Z7818 u104 104),(R u1 Z91 1)⟩,⟨Z1298,(R (R (R Z5023 u12 12) u38 38) u76 76),Z1298,Z1298⟩,⟨Z2146,(R Z5815 u38 38),Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z6871,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R Z4574 u112 112),Z354,Z354⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5168 u112 112),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2343,(R Z6052 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7132,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4826,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,Z5454,Z1815,Z1815⟩,⟨(R u49 Z2544 49),(R (R Z6215 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R (R Z7232 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z924,(R (R (R Z4929 u12 12) u76 76) u84 84),Z924,Z924⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5708 u38 38),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6655,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3725,(R Z7487 u85 85),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4063 u12 12) u76 76),Z7850,Z153⟩,⟨(R Z1338 u82 82),(R (R Z5042 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2203,(R Z5840 u106 106),Z2203,Z2203⟩,⟨(R u124 Z3117 124),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4694 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5214 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2370 u38 38),(R (R Z6104 u18 18) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3273 63),(R Z7165 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4858,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1832,Z5534,Z1832,Z1832⟩,⟨(R u113 Z2632 113),Z6283,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z990,(R (R Z4965 u12 12) u76 76),Z990,Z990⟩,⟨(R Z2028 u104 104),(R Z5733 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2885 u24 24),(R Z6703 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3761,(R Z7668 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R Z7749 u104 104),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4990 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2089,Z5767,Z2089,Z2089⟩,⟨Z2961,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,Z5091,Z1395,Z1395⟩,⟨Z2244,Z5939,Z2244,Z2244⟩,⟨(R u127 Z3165 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,Z4754,Z484,Z484⟩,⟨Z1754,(R (R Z5264 u84 84) u112 112),Z1754,Z1754⟩,⟨Z2475,(R (R Z6170 u18 18) u82 82),Z2475,Z2475⟩,⟨Z3355,(R (R Z7187 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z4888 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1865 u104 104),(R Z5567 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 Z2687 124),Z6555,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3647,(R (R Z7280 u18 18) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7776 u104 104),(R u1 Z36 1)⟩,⟨Z1271,(R (R Z5009 u12 12) u76 76),Z1271,Z1271⟩,⟨(R Z2133 u106 106),(R (R Z5797 u38 38) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R Z6849 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4518 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1492,(R Z5148 u38 38),Z1492,Z1492⟩,⟨Z2319,Z6008,Z2319,Z2319⟩,⟨(R u94 Z3222 94),Z7064,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4802,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,(R Z5291 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2528 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,(R (R Z7219 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4915 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1906,(R Z5628 u112 112),Z1906,Z1906⟩,⟨(R (R Z2779 u22 22) u38 38),Z6608,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,Z7357,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R Z7826 u104 104),(R u65 Z116 65)⟩,⟨(R (R Z1313 u18 18) u30 30),(R (R (R Z5028 u12 12) u38 38) u76 76),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2150,(R Z5820 u106 106),Z2150,Z2150⟩,⟨(R u124 Z3105 124),(R Z6876 u118 118),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4606 u38 38) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5174 u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2348,(R Z6068 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z7136,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4837,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1820,(R Z5473 u38 38),Z1820,Z1820⟩,⟨(R u113 Z2569 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z940,(R (R (R (R Z4933 u12 12) u76 76) u84 84) u112 112),Z940,Z940⟩,⟨Z1978,(R Z5713 u112 112),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6663,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,Z7646,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4077 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1364,(R (R (R Z5047 u12 12) u76 76) u112 112),Z1364,Z1364⟩,⟨Z2214,(R Z5846 u106 106),Z2214,Z2214⟩,⟨(R u124 Z3121 124),(R (R (R Z6912 u18 18) u70 70) u82 82),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4726,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5224 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2394,Z6131,Z2394,Z2394⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7169,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4864 u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1836,(R Z5538 u112 112),Z1836,Z1836⟩,⟨(R u113 Z2636 113),Z6428,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R (R (R Z4970 u12 12) u38 38) u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2037,(R Z5743 u112 112),Z2037,Z2037⟩,⟨Z2912,(R Z6727 u70 70),Z2912,Z2912⟩,⟨Z3765,(R Z7672 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7754,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4994 u12 12) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2096,(R Z5771 u106 106),Z2096,Z2096⟩,⟨(R Z2986 u60 60),Z6819,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5108 u106 106),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5959,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3182,(R (R Z7043 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z506 u76 76),Z4763,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1761,(R (R Z5270 u84 84) u106 106),Z1761,Z1761⟩,⟨Z2479,(R (R (R Z6175 u18 18) u82 82) u85 85),Z2479,Z2479⟩,⟨Z3373,(R (R (R Z7193 u18 18) u82 82) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z749 79),Z4897,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1870 u104 104),(R Z5573 u112 112),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2706 49),(R Z6564 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R (R Z7284 u18 18) u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R (R Z7780 u104 104) u118 118),(R u1 Z42 1)⟩,⟨Z1282,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1282,Z1282⟩,⟨Z2138,(R Z5802 u38 38),Z2138,Z2138⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6853,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4533,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1530 94),Z5154,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2329,(R Z6023 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3237 63),Z7108,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4815,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1798,(R (R Z5299 u84 84) u112 112),Z1798,Z1798⟩,⟨(R u113 Z2533 113),(R (R (R Z6205 u18 18) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R Z7223 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4920 u12 12) u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1918,(R Z5656 u106 106),Z1918,Z1918⟩,⟨(R u63 Z2814 63),(R Z6623 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R (R Z7427 u85 85) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,Z7833,(R u65 Z127 65)⟩,⟨Z1318,(R (R (R Z5032 u12 12) u76 76) u112 112),Z1318,Z1318⟩,⟨Z2154,(R Z5828 u112 112),Z2154,Z2154⟩,⟨(R u124 Z3109 124),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4638,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5182,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2354,(R Z6080 u70 70),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z7155 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4849,Z676,Z676⟩,⟨Z1824,(R Z5489 u106 106),Z1824,Z1824⟩,⟨Z2594,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2594,Z2594⟩,⟨Z3559,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4954 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2001,(R (R Z5718 u38 38) u106 106),Z2001,Z2001⟩,⟨Z2862,Z6675,Z2862,Z2862⟩,⟨Z3739,Z7651,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4088 u12 12) u38 38) u76 76),Z180,Z180⟩,⟨Z1371,(R (R Z5055 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2223,Z5856,Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4739 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5231 u84 84) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2398 u112 112),Z6140,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3319,(R (R (R Z7173 u18 18) u82 82) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4869 u38 38) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1843,Z5546,Z1843,Z1843⟩,⟨Z2654,(R Z6466 u104 104),Z2654,Z2654⟩,⟨Z3618,(R (R Z7267 u18 18) u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1129,(R (R (R Z4975 u12 12) u76 76) u112 112),Z1129,Z1129⟩,⟨Z2047,(R Z5749 u112 112),Z2047,Z2047⟩,⟨(R u49 Z2929 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3773,Z7678,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3797,(R Z7683 u118 118),(R u1 Z6 1)⟩,⟨(R u88 Z1161 88),(R (R Z4981 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2052 u38 38),(R (R Z5757 u38 38) u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4106 u12 12) u76 76) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1387,(R (R Z5064 u38 38) u84 84),Z1387,Z1387⟩,⟨Z2236,Z5867,Z2236,Z2236⟩,⟨(R u127 Z3151 127),(R Z6976 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z465,(R (R (R Z4744 u12 12) u76 76) u106 106),Z465,Z465⟩,⟨(R Z1733 u38 38),(R Z5248 u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6151,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z7180 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),Z4878,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1852,(R Z5554 u38 38),Z1852,Z1852⟩,⟨Z2670,Z6536,Z2670,Z2670⟩,⟨Z3635,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,Z7760,(R u65 Z28 65)⟩,⟨Z1242,(R (R Z5002 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2108,(R Z5783 u112 112),Z2108,Z2108⟩,⟨(R u124 Z2992 124),Z6825,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4238 u84 84) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1447,Z5138,Z1447,Z1447⟩,⟨Z2295,Z5982,Z2295,Z2295⟩,⟨(R Z3201 u30 30),(R (R Z7048 u18 18) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4774 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1774,(R (R (R Z5281 u38 38) u84 84) u112 112),Z1774,Z1774⟩,⟨(R u49 Z2519 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3392,(R (R (R Z7198 u18 18) u82 82) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4906 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),Z5587,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6584,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3680,(R (R Z7289 u18 18) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3884,(R Z7794 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z1288,(R (R Z5020 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2143,(R Z5810 u38 38),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4553 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1539 94),(R Z5162 u38 38),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2340,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4822 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,(R Z5427 u112 112),Z1812,Z1812⟩,⟨Z2541,(R (R Z6211 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3506,(R (R Z7229 u18 18) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1955,(R (R Z5689 u106 106) u112 112),Z1955,Z1955⟩,⟨(R u127 Z2834 127),(R Z6640 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3710,(R (R Z7470 u85 85) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4050 u12 12) u76 76),(R Z7842 u118 118),Z141⟩,⟨(R u94 Z1327 94),(R (R (R (R Z5038 u12 12) u76 76) u106 106) u112 112),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2191,Z5836,Z2191,Z2191⟩,⟨(R u124 Z3114 124),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4662 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5191,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2364,(R (R Z6096 u70 70) u118 118),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z7161 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4854,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1829,(R Z5528 u112 112),Z1829,Z1829⟩,⟨(R u113 Z2622 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3581,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3581,Z3581⟩⟩,⟨⟨Z978,(R (R Z4960 u12 12) u76 76),Z978,Z978⟩,⟨(R Z2024 u104 104),(R Z5728 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2882 u24 24),Z6691,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3758,Z7664,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,Z7736,(R u1 Z12 1)⟩,⟨(R Z1181 u85 85),(R (R Z4985 u12 12) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2084,Z5763,Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4145,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,(R (R Z5069 u84 84) u112 112),Z1392,Z1392⟩,⟨Z2241,Z5922,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7023 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4748 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1737 u38 38),(R (R Z5259 u38 38) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6159,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R (R Z7184 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R Z4884 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1859,(R Z5562 u112 112),Z1859,Z1859⟩,⟨(R u124 Z2681 124),Z6548,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3642,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7765,(R u65 Z32 65)⟩,⟨Z1264,(R (R Z5006 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2128,(R (R Z5792 u38 38) u112 112),Z2128,Z2128⟩,⟨(R u124 Z3004 124),(R Z6841 u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4379,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1479 94),(R Z5144 u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2316,Z6000,Z2316,Z2316⟩,⟨Z3215,(R (R Z7052 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4780 u84 84) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1786,(R Z5287 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2525 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R (R Z7215 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4912 u12 12) u38 38) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,(R Z5613 u112 112),Z1900,Z1900⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6595 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3688,Z7333,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R Z7819 u104 104),(R u1 Z92 1)⟩,⟨Z1304,(R (R (R Z5024 u12 12) u38 38) u76 76),Z1304,Z1304⟩,⟨Z2147,(R Z5817 u106 106),Z2147,Z2147⟩,⟨(R u124 Z3099 124),Z6873,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z364,(R Z4590 u38 38),Z364,Z364⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5169,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2344,(R Z6063 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7133,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4828,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,(R Z5457 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2546 49),(R (R Z6216 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3522,(R (R Z7233 u18 18) u82 82),Z3522,Z3522⟩⟩,⟨⟨Z925,(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),Z925,Z925⟩,⟨(R (R Z1975 u70 70) u118 118),Z5709,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2846 127),Z6656,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3726,Z7568,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4066 u12 12) u76 76),(R Z7852 u118 118),Z160⟩,⟨Z1341,(R (R (R Z5043 u12 12) u76 76) u112 112),Z1341,Z1341⟩,⟨Z2204,(R Z5842 u106 106),Z2204,Z2204⟩,⟨(R u124 Z3118 124),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4696 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5217 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2372 u38 38),Z6108,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3274 63),Z7166,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4859 u38 38),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1833,(R Z5535 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2633 113),(R Z6302 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R (R Z7260 u18 18) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z4966 u12 12) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2029,(R (R Z5734 u106 106) u112 112),Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3762,(R Z7669 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7751 u104 104),(R u65 Z20 65)⟩,⟨(R u88 Z1216 88),(R (R Z4991 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2090,(R Z5768 u106 106),Z2090,Z2090⟩,⟨Z2965,(R (R Z6763 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R Z4162 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1396,Z5104,Z1396,Z1396⟩,⟨Z2247,Z5943,Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R (R (R Z7038 u18 18) u82 82) u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4757,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1757,(R Z5265 u84 84),Z1757,Z1757⟩,⟨Z2476,(R (R Z6171 u18 18) u82 82),Z2476,Z2476⟩,⟨Z3357,(R (R (R Z7189 u18 18) u82 82) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R Z4890 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1866 u104 104),(R (R Z5568 u106 106) u112 112),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z2690 124),Z6556,(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3651,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7777 u104 104),(R u1 Z37 1)⟩,⟨Z1273,(R (R Z5011 u12 12) u76 76),Z1273,Z1273⟩,⟨(R Z2134 u106 106),(R (R (R Z5798 u38 38) u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3030 63),Z6850,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4522,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1499 u85 85),Z5149,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2326,Z6011,Z2326,Z2326⟩,⟨(R Z3224 u118 118),(R (R Z7075 u85 85) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4803,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2529 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4916 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1907,(R (R Z5634 u106 106) u112 112),Z1907,Z1907⟩,⟨Z2806,Z6612,Z2806,Z2806⟩,⟨Z3692,(R Z7363 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R Z7829 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R (R Z5029 u12 12) u76 76) u106 106),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2151,(R Z5822 u106 106),Z2151,Z2151⟩,⟨(R u124 Z3106 124),Z6877,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4610 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2349,(R Z6072 u70 70),Z2349,Z2349⟩,⟨(R u127 Z3257 127),(R Z7152 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4838,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R (R Z5477 u38 38) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2570 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3540,(R (R Z7237 u18 18) u82 82),Z3540,Z3540⟩⟩,⟨⟨Z941,(R (R (R Z4934 u12 12) u76 76) u84 84),Z941,Z941⟩,⟨Z1989,Z5714,Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z6667 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,Z7647,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4078 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1366,(R (R Z5050 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2217,(R (R Z5847 u106 106) u112 112),Z2217,Z2217⟩,⟨(R u124 Z3122 124),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4733 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5226 u38 38) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6132,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7170 u118 118),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z710,Z4865,Z710,Z710⟩,⟨Z1837,Z5539,Z1837,Z1837⟩,⟨Z2645,Z6432,Z2645,Z2645⟩,⟨Z3615,(R (R Z7264 u18 18) u82 82),Z3615,Z3615⟩⟩,⟨⟨Z1038,(R (R Z4971 u12 12) u76 76),Z1038,Z1038⟩,⟨Z2038,Z5744,Z2038,Z2038⟩,⟨(R u49 Z2920 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3767,Z7673,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z7755,(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2099,(R Z5773 u106 106),Z2099,Z2099⟩,⟨(R Z2988 u60 60),Z6820,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4210 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u124 Z1424 124),Z5110,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5960,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3189,(R (R Z7044 u18 18) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4764 u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z5273 u84 84) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2510 49),(R (R (R Z6176 u18 18) u82 82) u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R (R (R Z7194 u18 18) u82 82) u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R Z4898 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5577 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6568,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7784,(R u1 Z44 1)⟩,⟨Z1283,(R (R Z5015 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2139,(R (R Z5803 u38 38) u112 112),Z2139,Z2139⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6854 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4535,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5156,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2330,(R Z6024 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z7112,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4816,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,(R (R Z5303 u84 84) u112 112),Z1799,Z1799⟩,⟨(R u113 Z2534 113),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z7224 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1919,Z5658,Z1919,Z1919⟩,⟨(R u63 Z2815 63),(R Z6624 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,(R Z7428 u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4022 u106 106),(R Z7835 u118 118),(R u65 Z128 65)⟩,⟨(R u94 Z1320 94),(R (R Z5033 u12 12) u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2155,Z5829,Z2155,Z2155⟩,⟨(R u124 Z3110 124),(R Z6895 u70 70),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4646,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2355,(R Z6083 u70 70),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7157 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z680,(R Z4850 u38 38),Z680,Z680⟩,⟨Z1825,(R (R Z5490 u106 106) u112 112),Z1825,Z1825⟩,⟨(R u49 Z2597 49),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3561,(R (R Z7251 u18 18) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4955 u12 12) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2002,(R Z5719 u38 38),Z2002,Z2002⟩,⟨Z2865,Z6676,Z2865,Z2865⟩,⟨Z3741,(R Z7653 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4090 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1375,(R Z5058 u84 84),Z1375,Z1375⟩,⟨Z2224,(R Z5857 u112 112),Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z6920 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4740 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5232 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2399 u106 106),(R Z6144 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3320,(R (R Z7175 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4872 u38 38) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1844,(R Z5547 u112 112),Z1844,Z1844⟩,⟨Z2660,Z6472,Z2660,Z2660⟩,⟨Z3619,(R (R Z7269 u18 18) u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1141,(R (R Z4976 u12 12) u76 76),Z1141,Z1141⟩,⟨Z2048,Z5751,Z2048,Z2048⟩,⟨(R u49 Z2932 49),(R (R (R Z6749 u18 18) u82 82) u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,Z7679,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35857 ok35857)
