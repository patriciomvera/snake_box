import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35114 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 90117) (lf 90117)) (node (lf 1315106069726666756) (lf 95668786282536) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 114912858300615) (lf 93467883945996) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255283307) (lf 8560226089090658467876) (lf 8255283307) (lf 8255283307))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944578930204810) (lf 100067235512366) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327135158293) (lf 114360618450986) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 1044956066809086000) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 8855139796094808195088) (lf 117108257235077) (lf 117108257235077)) (node (lf 1378164162030886930) (lf 8265105215404137693238) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 138003407855819) (lf 14093746258) (lf 138003407855819) (lf 138003407855819)) (lf 16712114409)) (node (node (lf 85835946946058649289785356) (lf 1245208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 1004384090159480844) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 909808493555744788) (lf 1925349) (lf 1925349)) (lf 2056415))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 9932505108) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314407980) (lf 9002920926362240368678) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745222795) (lf 3342701) (lf 11745222795) (lf 11745222795)) (node (lf 33538393350157) (lf 102266795671606) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832803989) (lf 884784) (lf 14832803989) (lf 14832803989)) (node (lf 13724918087124272316500) (lf 1098979471933669432) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893331) (lf 8855211853688846254096) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 138552693194836) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 6789140486433576091660) (lf 68725987057749) (lf 68725987057749)) (lf 16980599027)) (node (node (lf 103914386137229) (lf 8855446045267516456984) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248526521) (lf 1004417076045676564) (lf 17248526521) (lf 17248526521)) (node (lf 6778560549) (lf 9002893894868871446548) (lf 6778560549) (lf 6778560549)) (lf 17249018097))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 8855220876281263800364) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898670224) (lf 97867541135396) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 9002920928561263624234) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233932) (lf 3424633) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 114361826410556) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 8560235113882099269700) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 100065222246416) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 8855401042256591503444) (lf 12416639129) (lf 12416639129)) (node (lf 9298167940976811344028) (lf 846753699786522636) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 68727329235005)) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 6912925767) (lf 122608700391472) (lf 6912925767) (lf 6912925767)) (node (lf 16577798375) (lf 6789167521225479897124) (lf 16577798375) (lf 16577798375)) (lf 3293453))) (node (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 1044936279962468516) (lf 113261241024556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 133605361361107) (lf 103365233573926) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074449) (lf 909834881834975280) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159665344664) (lf 120959567364166) (lf 123159665344664) (lf 123159665344664)) (node (lf 9150697582724241866934) (lf 990906274479308880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 9297861658262689251352) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 778288) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 738671705970737172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1139548161054572732)) (node (node (lf 6509830169) (lf 123155772080156) (lf 6509830169) (lf 6509830169)) (node (lf 180326886932550) (lf 1004413780866187334) (lf 180326886932550) (lf 180326886932550)) (node (lf 108807751488355205487820840) (lf 1044925280483147812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473689)))) (node (node (node (node (lf 1161938600137375748) (lf 3326247) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125905692565637) (lf 8264925063722461151272) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912858267791) (lf 107761535320076) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 9002956954059747770404) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523466) (lf 3514795) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538393350187) (lf 116559910174766) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135043605) (lf 11409391658) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1099005860212703280) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848893111279762) (lf 92368640737296) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102266796662930) (lf 116562057658446) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956933029675210) (lf 134155183489116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141303956185273)) (node (node (lf 85837127663781805736230924) (lf 119856968712216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 1004406080392364044) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990891) (lf 1044916484390125588) (lf 1990891) (lf 1990891)) (lf 1153058960071049438))) (node (node (node (lf 11074117765) (lf 3227955) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 117659019165736) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 107762072190996) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 936842186350526506) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3441009) (lf 13892968591) (lf 13892968591)) (node (lf 59927477723173) (lf 117659958689846) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206597) (lf 120958225186866) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 8560235109484052758588) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 95667175669776) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 136353804124246) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861204) (lf 7748371178268217606156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846315739)) (node (node (lf 6936696433977169445004) (lf 6420223628153316507676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140750106329248) (lf 1099000914557960212) (lf 140750106329248) (lf 140750106329248)) (node (lf 16443547845) (lf 936830093601931284) (lf 16443547845) (lf 16443547845)) (lf 2105569))) (node (node (node (lf 891803995751956615) (lf 3293509) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339370061861) (lf 1409068) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033618231379) (lf 108862657576996) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 1044928579286925354) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 25841409253391) (lf 1785946) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 12617351228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 9003056050843736145988) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 123154966773776) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297241) (lf 9298240000213807661152) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1044912086343614476) (lf 1826911) (lf 1826911)) (lf 114852675792886373586534460)) (node (node (lf 1269911) (lf 1277980) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511622) (lf 14966161456) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040911015) (lf 8117333094534983532580) (lf 16040911015) (lf 16040911015)) (lf 3440913))) (node (node (node (lf 15944059559947) (lf 3227987) (lf 15944059559947) (lf 15944059559947)) (node (lf 32438747504683) (lf 123156845821996) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 114360350015526) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507124957392) (lf 107759387836464) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15944596496403) (lf 6198790635077291409424) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695688745) (lf 123159664394326) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354475966616) (lf 115462277578826) (lf 136354475966616) (lf 136354475966616)) (node (lf 13872496543863466164280) (lf 9003002015344788996178) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 6420241640352802766872) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393243) (lf 14966882372) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821469) (lf 8117306064141126238228) (lf 17248821469) (lf 17248821469)) (lf 1007735)) (node (node (lf 1319069) (lf 8855446047466539712540) (lf 1319069) (lf 1319069)) (node (lf 1486246157188972619) (lf 1004418179181199434) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803301) (lf 7674692301558441803812) (lf 136905372803301) (lf 136905372803301)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 1138823) (lf 1138823)) (node (lf 125355601207428) (lf 102265856147496) (lf 125355601207428) (lf 125355601207428)) (node (lf 131405532684431) (lf 115458116829196) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 9003056033251550101540) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3260771) (lf 3154255887) (lf 3154255887)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 12616958000) (lf 14295916693) (lf 14295916693)) (node (lf 16309182643) (lf 7748515317645549535288) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 8855193839290336739344) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322962) (lf 131955220676686) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056315)) (node (node (lf 103914386186381) (lf 8855256894083166552088) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091053) (lf 1099000914021089292) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 7748461254658811691028) (lf 7852597349) (lf 7852597349)) (lf 8658067553))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 819750800968704134) (lf 136350717116456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62128917192721) (lf 115458653700116) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1098971775351783466) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398541) (lf 3539313) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915460059301) (lf 138550679928886) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 103366441533496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 9003002003250161090620) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 1179664) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685179542) (lf 136354072559706) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890977949) (lf 9002749775282748817420) (lf 123709890977949) (lf 123709890977949)) (lf 16846119099)) (node (node (lf 8117414155484147122316) (lf 8855193845887406506012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 1004410480183771174) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 9002956945263654748180) (lf 1892455) (lf 1892455)) (lf 3227907))) (node (node (node (lf 5033385995) (lf 3457353) (lf 5033385995) (lf 5033385995)) (node (lf 10920940896786378440740) (lf 119858310889516) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 50033618214931) (lf 120957285662756) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695729) (lf 97863783039024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570453523) (lf 3416479) (lf 5570453523) (lf 5570453523)) (node (lf 96218744414351) (lf 2064508) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950551) (lf 115461874925636) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 9003056051943247773766) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 9298140877041540218896) (lf 1269787) (lf 1269787)) (node (lf 1116994424628641944) (lf 9932627988) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 778319) (lf 9002839847275296391180) (lf 778319) (lf 778319)) (lf 141304224719069)) (node (node (lf 1826967) (lf 119857237147676) (lf 1826967) (lf 1826967)) (node (lf 117661570228358) (lf 1004413780195098684) (lf 117661570228358) (lf 117661570228358)) (node (lf 9076870068535266164902) (lf 801730896981262372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178773))) (node (node (node (lf 9887652990688889487364) (lf 3359063) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218878664843) (lf 8265069181109560524844) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970819895442) (lf 11140956198) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1990771) (lf 1098989367538040880) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 83572547584016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 62125695672337) (lf 138553095848026) (lf 62125695672337) (lf 62125695672337)) (node (lf 67626072694859) (lf 134153975529546) (lf 67626072694859) (lf 67626072694859)) (lf 16712130805)) (node (node (lf 1286173) (lf 7600833261072361553944) (lf 1286173) (lf 1286173)) (node (lf 846779546229620890) (lf 14966997074) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746397716005126304) (lf 747678905225494548) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 909375)) (node (node (lf 1319057) (lf 6715389554328785485864) (lf 1319057) (lf 1319057)) (node (lf 128657491869899) (lf 1004418179583852624) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117024664621465828) (lf 8117450188125295378468) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359007)))) (node (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125265038) (lf 134149814779916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792429613) (lf 8117414160427787976742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956875) (lf 3178861) (lf 9731956875) (lf 9731956875)) (node (lf 59926403964941) (lf 136351119769646) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470319301) (lf 13959299120) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 945857084065988664) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 6715389541134645952528) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 119860995244116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 8559955859918876213260) (lf 53332555816989) (lf 53332555816989)) (lf 8389615675)) (node (node (lf 121506840682645) (lf 119856968712216) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 7674728321559367811092) (lf 7315693637) (lf 7315693637)) (lf 17249050873))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981531652230) (lf 9298239969427482083368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 134150351650836) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 8560136020396645777450) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059469) (lf 3342709) (lf 114908697059469) (lf 114908697059469)) (node (lf 103365704237220) (lf 117660227125306) (lf 103365704237220) (lf 103365704237220)) (node (lf 12618104422856248672278) (lf 12348915768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863572) (lf 9002920942854914785348) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330428900450345598996) (lf 119856431841296) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890928797) (lf 8560054939110678544396) (lf 123709890928797) (lf 123709890928797)) (lf 70926889558125)) (node (node (lf 221207) (lf 8043555121041219354652) (lf 221207) (lf 221207)) (node (lf 125358554259588) (lf 1004413778987139114) (lf 125358554259588) (lf 125358554259588)) (node (lf 7047274535) (lf 9003056024455457079316) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 11476770955) (lf 3260747) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160359) (lf 100067101294636) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972421138) (lf 93469628776486) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111225898279995991999184976) (lf 1044938474622779440) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 96218677297294) (lf 123159127523406) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101239449) (lf 134153572876356) (lf 15101239449) (lf 15101239449)) (node (lf 16577880247) (lf 9003056054142271029322) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 85772107743256) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 11006631972) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 8117504218126684389388) (lf 1827023) (lf 1827023)) (lf 1153060609606975708)) (node (node (lf 2214830105) (lf 113260167282716) (lf 2214830105) (lf 2214830105)) (node (lf 5436399685) (lf 1004418178778546244) (lf 5436399685) (lf 5436399685)) (node (lf 8121098345) (lf 909817289648767012) (lf 8121098345) (lf 8121098345)) (lf 3326229))) (node (node (node (lf 95118293049483) (lf 3277149) (lf 95118293049483) (lf 95118293049483)) (node (lf 129205167055019) (lf 9298167914032467279916) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 103365502009386) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 1098992666072973360) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 9297843639466133225488) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 7600896327959819272246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733439131) (lf 13959528528) (lf 121510733439131) (lf 121510733439131)) (lf 16712130745)) (node (node (lf 33537050976269) (lf 7600842268271616311320) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126002723126591642) (lf 1826924) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 765693303735009300) (lf 942183) (lf 942183)) (lf 2105583)) (node (node (lf 1315075283132653572) (lf 8264916056523206393896) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1053962173398212746) (lf 122610311331932) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117024664621465768) (lf 8560181053094384680996) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 6715398561528040243240) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405666967755) (lf 9395634188) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 936838889694953508) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053944579064422538) (lf 102266258800686) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045637) (lf 115460130095146) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 120953527566384) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 9297861653864642740240) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816619585683) (lf 116560715481146) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 134154512400466) (lf 120410684874907) (lf 120410684874907)) (lf 136905641238713)) (node (node (lf 85837127537679366701088780) (lf 113259898847256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 1004393985764278284) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 936830091722620948) (lf 1990885) (lf 1990885)) (lf 2023663))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 102265856147496) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436465169) (lf 97866467393556) (lf 5436465169) (lf 5436465169)) (node (lf 13429788191944845590572) (lf 9002956955159259398182) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 59927477755949) (lf 1490998) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443416773) (lf 16375513136) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781798484) (lf 8117477222917199183932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893319) (lf 9150359758868735950864) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 119861129461846) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 6936714439023520940044) (lf 53332555767837) (lf 53332555767837)) (lf 16980599019)) (node (node (lf 121506572181645) (lf 9298167903037351002136) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248526497) (lf 1004418175557320724) (lf 17248526497) (lf 17248526497)) (node (lf 16443580645) (lf 8560181044298291658772) (lf 16443580645) (lf 16443580645)) (lf 2105593))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 9150368781461153497132) (lf 31339370061863) (lf 31339370061863)) (node (lf 1080987069898670224) (lf 101166076067876) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 8117504234619358806058) (lf 16040714415) (lf 16040714415))) (node (node (lf 114359947894926) (lf 3449251) (lf 114359947894926) (lf 114359947894926)) (node (lf 26941189349415) (lf 1687630) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 115461338054716) (lf 16577650887) (lf 16577650887)) (node (lf 8121147495) (lf 9002956971651933814852) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 7896026197850478526480) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 9298167936022699835476) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 882782497342357516) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 68726792364093)) (node (node (lf 1319063) (lf 95667980976156) (lf 1319063) (lf 1319063)) (node (lf 5839052807) (lf 122609103093808) (lf 5839052807) (lf 5839052807)) (node (lf 15638257863) (lf 6936741473815424745508) (lf 15638257863) (lf 15638257863)) (lf 3326221))) (node (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 127555698237606) (lf 116559775957036) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410819158163) (lf 107763280150566) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419314385) (lf 945863679390810160) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161436819) (lf 3506559) (lf 14161436819) (lf 14161436819)) (node (lf 26941189365777) (lf 131955623329876) (lf 26941189365777) (lf 26941189365777)) (node (lf 1117015867253227672) (lf 127556637229126) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 9003002014245277368400) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 6346436649659320827928) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 1826864) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095471648) (lf 7231862348601457147924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1153060609204125884)) (node (node (lf 6509830161) (lf 131951865233436) (lf 6509830161) (lf 6509830161)) (node (lf 180326886932548) (lf 1004423676470984774) (lf 180326886932548) (lf 180326886932548)) (node (lf 136905372803303) (lf 90167201628196) (lf 136905372803303) (lf 136905372803303)) (lf 3490073)))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 94569275629700) (lf 8855220874082240544808) (lf 94569275629700) (lf 94569275629700)) (node (lf 131405666967695) (lf 108861046964236) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 990882085223497764) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3539297) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131661) (lf 117659421818926) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832804051) (lf 134151828045866) (lf 14832804051) (lf 14832804051)) (node (lf 16577880243) (lf 134148204101680) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 92368640737296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133053390700723) (lf 117661569302606) (lf 133053390700723) (lf 133053390700723)) (node (lf 8191345281055680184474) (lf 15570141288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018041)) (node (node (lf 86322065875085) (lf 123155503644696) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 1004417075508805644) (lf 139100906021037) (lf 139100906021037)) (node (lf 133056612319460) (lf 81371108605972) (lf 133056612319460) (lf 133056612319460)) (lf 2105473))) (node (node (node (lf 13221601413) (lf 3309875) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774343) (lf 119858042454056) (lf 127004935774343) (lf 127004935774343)) (node (lf 7584096337) (lf 108861583835156) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 990885382684278826) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59926403915789) (lf 119858981978166) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 127555295051826) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 9002956967253887303740) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 8855220860888101011472) (lf 14429642899) (lf 14429642899)) (node (lf 828762948696850582) (lf 138552827412566) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12839492372788973043740) (lf 8117306059743079727116) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16846315707)) (node (node (lf 8117288054694580748428) (lf 92369446043676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17181409440) (lf 1004410480049553444) (lf 17181409440) (lf 17181409440)) (node (lf 16443547813) (lf 9002947938064399990804) (lf 16443547813) (lf 16443547813)) (lf 3162371))) (node (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128485) (lf 113261241024556) (lf 57727649128485) (lf 57727649128485)) (node (lf 63227757764691) (lf 111061680865316) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129856946225) (lf 882803388063301680) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (node (lf 91277957943850287122169870) (lf 1835104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101255893) (lf 108864805060676) (lf 15101255893) (lf 15101255893)) (node (lf 7986798647) (lf 1098986069003436100) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 131951059927056) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 122608700391487) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 76973062094860) (lf 794719) (lf 794719)) (lf 139105067245789)) (node (node (lf 1269903) (lf 113260167282716) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 134155384815664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 8560054952304818077732) (lf 16577781959) (lf 16577781959)) (lf 3457297))) (node (node (node (lf 15944059559941) (lf 3277139) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736874783114616842) (lf 131952938975276) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1089990970954121427) (lf 115459861659686) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140753663541456) (lf 1098986069003108400) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688721) (lf 138552827412566) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 120959835799626) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 9003056058540317540434) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 94568200896536) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 14966898758) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 8560027921910960783380) (lf 15101304993) (lf 15101304993)) (lf 1007727)) (node (node (lf 15100813469) (lf 9298239962830412316700) (lf 15100813469) (lf 15100813469)) (node (lf 1486246156383641610) (lf 1004423676739420234) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 132506789388457) (lf 8560136017098110894116) (lf 132506789388457) (lf 132506789388457)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 1376296) (lf 125355869642884) (lf 125355869642884)) (node (lf 8781650092566125297862) (lf 120955675049996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126030764498567338) (lf 1098968476817391652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 3309923) (lf 5301739535) (lf 5301739535)) (node (lf 59926403964965) (lf 100067235512366) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785989) (lf 13153894448) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056519836713138) (lf 9002893914660080746552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910035) (lf 9297915697060171284496) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 136353267253326) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 666609713886167052) (lf 1810525) (lf 1810525)) (lf 8389615731)) (node (node (lf 121506572230797) (lf 113259898847256) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 1004392886789505044) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 828743702544842772) (lf 7047258181) (lf 7047258181)) (lf 8658034801))) (node (node (node (lf 882795696851353733) (lf 3506487) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1035927981531660455) (lf 138549740404776) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132506252353743) (lf 120956211920916) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 8117396148228301717546) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728588) (lf 3178869) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 95119232770189) (lf 1523770) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 107764488110136) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 9003056046445689634876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026202252887867526) (lf 113259361976336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 138553095848026) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766869) (lf 765688905688498188) (lf 139103053766869) (lf 139103053766869)) (lf 9298289549712696230074)) (node (node (lf 8117414157133615890572) (lf 94568469331996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15302557893) (lf 1004413778718703654) (lf 15302557893) (lf 15302557893)) (node (lf 7449944167) (lf 8560280123490093989908) (lf 7449944167) (lf 7449944167)) (lf 3285391))) (node (node (node (lf 5033517067) (lf 3539273) (lf 5033517067) (lf 5033517067)) (node (lf 10920940896786848227366) (lf 123156845821996) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12470512453668972429395) (lf 127554355527716) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 70926084186161) (lf 936849882931986480) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971431) (lf 116562057658446) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101255833) (lf 120959433146436) (lf 15101255833) (lf 15101255833)) (node (lf 16712130775) (lf 7748569370736682729546) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378259) (lf 9298167898639304491024) (lf 1946378259) (lf 1946378259)) (node (lf 1531963) (lf 9932890132) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 8560136003903971360780) (lf 1843423) (lf 1843423)) (lf 141304224719037)) (node (node (lf 1826959) (lf 123155772080156) (lf 1826959) (lf 1826959)) (node (lf 126457663250566) (lf 122608163848252) (lf 126457663250566) (lf 126457663250566)) (node (lf 1908841) (lf 828752495148138532) (lf 1908841) (lf 1908841)) (lf 3227925))) (node (node (node (lf 9887652997285959254020) (lf 3424599) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129204361732267) (lf 8855392013067104190508) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970954113170) (lf 134151559610406) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986913395) (lf 945870276460675120) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 8264825971336519286800) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62125695639569) (lf 131956428636256) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 115462680232016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905775554745)) (node (node (lf 15944730714125) (lf 7895981166252251250712) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486450858) (lf 14764703807) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876645) (lf 7231871355800711905300) (lf 876645) (lf 876645)) (lf 115457138689183988937637950)) (node (node (lf 15100813457) (lf 94569274638376) (lf 15100813457) (lf 15100813457)) (node (lf 119860593516682) (lf 1004423677142073424) (lf 119860593516682) (lf 119860593516682)) (node (lf 9150666052579048063144) (lf 8560172045895129923620) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440927)))) (node (node (node (node (lf 1409392645) (lf 3408175) (lf 1409392645) (lf 1409392645)) (node (lf 56628003266567) (lf 123156577386536) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092016033906830) (lf 90169885884436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 7748515307749944885286) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3244397) (lf 9731956871) (lf 9731956871)) (node (lf 33538393350181) (lf 8855419035764380090414) (lf 33538393350181) (lf 33538393350181)) (node (lf 117112149942421) (lf 14093533232) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 9002956965054864048184) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838659603) (lf 6862963493724590800912) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 123159530176596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 666609717912698892) (lf 68725718605909) (lf 68725718605909)) (lf 8255332411)) (node (node (lf 103914654638221) (lf 138548666662936) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 1004410478975811604) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 7748515297854340235284) (lf 7315693605) (lf 7315693605)) (lf 17249050865))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 131956429430990) (lf 91270471270436) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943823) (lf 8117450191423830261802) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817677) (lf 3252619) (lf 114909770817677) (lf 114909770817677)) (node (lf 95119165653132) (lf 119859250413626) (lf 95119165653132) (lf 95119165653132)) (node (lf 12618104422856248573974) (lf 134152767569976) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1117027414004498644) (lf 936856481880997956) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261038683667218452) (lf 123154966773776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 66524279136281) (lf 136355548954736) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 765688909715030028) (lf 139103053717661) (lf 139103053717661)) (lf 70926889558109)) (node (node (lf 221199) (lf 8264916049926136627228) (lf 221199) (lf 221199)) (node (lf 125358554259588) (lf 122606955888682) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449927719) (lf 1098959680724369428) (lf 7449927719) (lf 7449927719)) (lf 3408135))) (node (node (node (lf 13624254603) (lf 3293515) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 9297978762848117375020) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410953392339) (lf 11140464678) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 103361341259824) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 130853629149350) (lf 131955220676686) (lf 130853629149350) (lf 130853629149350)) (node (lf 16711852185) (lf 111063962566726) (lf 16711852185) (lf 16711852185)) (node (lf 16577781975) (lf 8117513262709334491216) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 85772107743256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 14966620196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 936825695555420172) (lf 1843297) (lf 1843297)) (lf 1153060609606975676)) (node (node (lf 2214830097) (lf 116558702215196) (lf 2214830097) (lf 2214830097)) (node (lf 7047012421) (lf 1004423676336767044) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642281) (lf 936838887815643172) (lf 66528037642281) (lf 66528037642281)) (lf 3375385))) (node (node (node (lf 86321394720901) (lf 3293533) (lf 86321394720901) (lf 86321394720901)) (node (lf 837765199746654346) (lf 9150666019036560490540) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995624981) (lf 107763548586026) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896979) (lf 990907372917112880) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670547) (lf 6198808649475800924176) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914660876304) (lf 131953610063926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 138003542139083) (lf 134154378182736) (lf 138003542139083) (lf 138003542139083)) (lf 141303956283625)) (node (node (lf 51129237020685) (lf 8264925054926368129048) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 16375513151) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 7231889370199221420052) (lf 942187) (lf 942187)) (lf 2105567)) (node (node (lf 1315106069726691365) (lf 8855211866882985787432) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449384) (lf 7748542328248197529636) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195173))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 95668786282536) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912858300559) (lf 101164465455116) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 8117513238520078680100) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3473761) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1417261) (lf 1425454) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 120957688315946) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 1098999263142838320) (lf 16443662547) (lf 16443662547))) (node (node (lf 702645114753925252) (lf 6346436645261274316816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 133603213631667) (lf 119859250413626) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855771) (lf 127558113624156) (lf 138003407855771) (lf 138003407855771)) (lf 16712114361)) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 1004396184787566604) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 945837291111579668) (lf 1925351) (lf 1925351)) (lf 2023647))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 113260972589096) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 101165002326036) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358828) (lf 846770192460939306) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745222791) (lf 3375473) (lf 11745222791) (lf 11745222791)) (node (lf 59926672416781) (lf 113261912113206) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295802005) (lf 107764085456946) (lf 14295802005) (lf 14295802005)) (node (lf 13724936103172250566740) (lf 8117504244514963456060) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282175639) (lf 9297933711458680799248) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 123159664394326) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 7453223273088327909388) (lf 68725987057693) (lf 68725987057693)) (lf 16980599003)) (node (node (lf 121508719730837) (lf 9150666008041444212760) (lf 121508719730837) (lf 121508719730837)) (node (lf 12617973920) (lf 1004423673115541524) (lf 12617973920) (lf 12617973920)) (node (lf 15638241477) (lf 7748569341049868779540) (lf 15638241477) (lf 15638241477)) (lf 17248952545))) (node (node (node (lf 13355901063) (lf 3227973) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128487) (lf 100067101294636) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429430928) (lf 103365099356196) (lf 131956429430928) (lf 131956429430928)) (node (lf 8855513644349823500462) (lf 936842188229836842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114359947894924) (lf 3506553) (lf 114359947894924) (lf 114359947894924)) (node (lf 26941189349391) (lf 1736788) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430036119) (lf 120958896275516) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 8560280149878373056580) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 113259361976336) (lf 12416393367) (lf 12416393367)) (node (lf 101717107875993) (lf 8855446081551400173658) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135028616763703452) (lf 945832893065068556) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 114852675792889672658288700)) (node (node (lf 1319055) (lf 100066027552796) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 122609640030256) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 7674611236765148987428) (lf 15638257831) (lf 15638257831)) (lf 3375377))) (node (node (node (lf 13624500363) (lf 3490127) (lf 13624500363) (lf 13624500363)) (node (lf 127555698237604) (lf 117659287601196) (lf 127555698237604) (lf 127555698237604)) (node (lf 133605361377491) (lf 108862791794726) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 990899676335603760) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 138552693194836) (lf 62125695688749) (lf 62125695688749)) (node (lf 136353804877976) (lf 13288439878) (lf 136353804877976) (lf 136353804877976)) (node (lf 66528306077753) (lf 1098992666073202768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 92369177608216) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 14966784056) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450596896) (lf 7674584206371291693076) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1056891)) (node (node (lf 10805813401) (lf 136349911810076) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 122608834936902) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1098968476816900132) (lf 132506789404841) (lf 132506789404841)) (lf 3522841)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 125355869667493) (lf 9150368779262130241576) (lf 125355869667493) (lf 125355869667493)) (node (lf 131405532717255) (lf 111060070252556) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 9003001990056021557284) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479523460) (lf 3162467) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926672416811) (lf 123156980039726) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916741) (lf 11945787440) (lf 14295916741) (lf 14295916741)) (node (lf 16846315731) (lf 8560136024794692288562) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 7600815242275805528080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 133053122240658) (lf 119860592590926) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029675162) (lf 134155988795496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712016057)) (node (node (lf 103914386186389) (lf 131951596797976) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 1004423672578670604) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1098959680723877908) (lf 1876069) (lf 1876069)) (lf 8658067577))) (node (node (node (lf 11074183301) (lf 3326259) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 123156577386536) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223377) (lf 111060607123476) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 1044928579018031146) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 59927477723149) (lf 123157516910646) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206549) (lf 11946262578) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 8560280145480326545468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 1107986675685277862) (lf 123159932829786) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890978005) (lf 8560027917512914272268) (lf 123709890978005) (lf 123709890978005)) (lf 16846250203)) (node (node (lf 8117414157133615939732) (lf 92369446043676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17181376672) (lf 1004413778584485924) (lf 17181376672) (lf 17181376672)) (node (lf 15369543845) (lf 8117513229723985657876) (lf 15369543845) (lf 15369543845)) (lf 3187075))) (node (node (node (lf 2885787659) (lf 3162439) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999397) (lf 116559775957036) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026200147) (lf 114360215797796) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926084186217) (lf 945853783786012720) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422773267) (lf 3375485) (lf 3422773267) (lf 3422773267)) (node (lf 91277957943850287122137102) (lf 1966192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711868629) (lf 111063828348996) (lf 16711868629) (lf 16711868629)) (node (lf 7986667575) (lf 8560235114981610897478) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 136349106503696) (lf 12416458905) (lf 12416458905)) (node (lf 16711622825) (lf 122610311200831) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 1098955282677366796) (lf 778331) (lf 778331)) (lf 139105067245757)) (node (node (lf 1826971) (lf 116558702215196) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 122607492759602) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 765702103854563364) (lf 16577781927) (lf 16577781927)) (lf 3490065))) (node (node (node (lf 24740957921293) (lf 3293523) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994736881380184383498) (lf 136350985551916) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 981902380739747986) (lf 120957419880486) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011731804368) (lf 1044943972181000240) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182728842672787832836) (lf 83572547584016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 26941055115281) (lf 123159932829786) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398278219) (lf 127556905664586) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 9003056064037875679324) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698373275) (lf 6715389545532692463640) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 14966931530) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821457) (lf 738671709997269012) (lf 17248821457) (lf 17248821457)) (lf 974959)) (node (node (lf 10805780625) (lf 6420241649148895789096) (lf 10805780625) (lf 10805780625)) (node (lf 1486246157188947978) (lf 122609103372362) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 136904835899561) (lf 846766897147379748) (lf 136904835899561) (lf 136904835899561)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 113260972589096) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 127552744914956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 882796790993518630) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239495) (lf 3342691) (lf 3154239495) (lf 3154239495)) (node (lf 33538124898317) (lf 113261375242286) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206611) (lf 13288128560) (lf 134705007206611) (lf 134705007206611)) (node (lf 2007157) (lf 8560226100085774745656) (lf 2007157) (lf 2007157))) (node (node (lf 1677910023) (lf 6420241635954756255760) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 138552290541646) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 7453151215494289850380) (lf 53332555817045) (lf 53332555817045)) (lf 8389615723)) (node (node (lf 121508719730843) (lf 116558433779736) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 1004393986301149204) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258149) (lf 9002839851673342902292) (lf 7047258149) (lf 7047258149)) (lf 8658034785))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 8855364989270316662824) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 123709085573265) (lf 127553281785876) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 828755797172748330) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103915460059277) (lf 113262180548666) (lf 103915460059277) (lf 103915460059277)) (node (lf 65426781003847) (lf 114361557975096) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 8117477227315245695044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1253401) (lf 116557896908816) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 6789167508031340363788) (lf 121510733455517) (lf 121510733455517)) (lf 2072701)) (node (node (lf 270359) (lf 6715389547731715719196) (lf 270359) (lf 270359)) (node (lf 14228693124) (lf 122606687453222) (lf 14228693124) (lf 14228693124)) (node (lf 7986815079) (lf 9003001981259928535060) (lf 7986815079) (lf 7986815079)) (lf 3293443))) (node (node (node (lf 9597722763) (lf 3162443) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 131952938975276) (lf 101716168335525) (lf 101716168335525)) (node (lf 12470512451469814947858) (lf 11006738468) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129722499121) (lf 101162317971504) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 131403384971407) (lf 117661569302606) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711868569) (lf 127556503011396) (lf 16711868569) (lf 16711868569)) (node (lf 16712130743) (lf 8117504252211544850506) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 9150666003643397701648) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 14966489108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 846753703007846412) (lf 1827035) (lf 1827035)) (lf 141304224522429)) (node (node (lf 999887088542466190) (lf 131951865233436) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 126458200121478) (lf 1004411581708681284) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584161895) (lf 846766893926055972) (lf 7584161895) (lf 7584161895)) (lf 3277077))) (node (node (node (lf 86321394720907) (lf 3490135) (lf 86321394720907) (lf 86321394720907)) (node (lf 102815948431499) (lf 8265123224305089069100) (lf 102815948431499) (lf 102815948431499)) (node (lf 1744981) (lf 11408900138) (lf 1744981) (lf 1744981)) (node (lf 8255348851) (lf 990906273405468720) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981046451145187332) (lf 8855121781696298680336) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11215841098488869093392) (lf 138553498501216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733439179) (lf 120960238452816) (lf 121510733439179) (lf 121510733439179)) (lf 16712130793)) (node (node (lf 51129237069845) (lf 95667712540696) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126003273486450842) (lf 14967079004) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942181) (lf 7748380189865518874644) (lf 942181) (lf 942181)) (lf 2105595)) (node (node (lf 1843361) (lf 7600833269868454576168) (lf 1843361) (lf 1843361)) (node (lf 128656686538890) (lf 1004423677276291154) (lf 128656686538890) (lf 128656686538890)) (node (lf 1080992019110461608) (lf 882795694166409252) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473695)))) (node (node (node (node (lf 2483134469) (lf 3506479) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794660253702) (lf 131952670539816) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 91269397528596) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 8117450189224807006246) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745239183) (lf 3260781) (lf 11745239183) (lf 11745239183)) (node (lf 26941055082509) (lf 9298140893534214635566) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 14764703792) (lf 14832804037) (lf 14832804037)) (node (lf 13724936103172250681444) (lf 990893080339775544) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838659591) (lf 94567664025616) (lf 5838659591) (lf 5838659591)) (node (lf 101717107957927) (lf 131955623329876) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 6272631652368769122316) (lf 51133398294557) (lf 51133398294557)) (lf 8255266875)) (node (node (lf 121506840682637) (lf 8265123213309972791320) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 1004411578487455764) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 8117450179329202356244) (lf 7852564549) (lf 7852564549)) (lf 17249050849))) (node (node (node (lf 9666409167489918418951) (lf 3522875) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 26940786663461) (lf 6715398563727063498796) (lf 26940786663461) (lf 26940786663461)) (node (lf 123159329751184) (lf 93469494558756) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040943791) (lf 882798992701292586) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3375481) (lf 87970662170764) (lf 87970662170764)) (node (lf 103365704237196) (lf 123157785346106) (lf 103365704237196) (lf 103365704237196)) (node (lf 14430134471) (lf 107764756545596) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980628) (lf 9002947964452679057476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1261038684137005078) (lf 131951059927056) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 66524279021593) (lf 138554572243056) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 801717702841729036) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 68727329366109)) (node (node (lf 188431) (lf 8855211860285916020764) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 122607492284464) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 6936723459416915230756) (lf 6912794663) (lf 6912794663)) (lf 3457287))) (node (node (node (lf 11476787339) (lf 3342667) (lf 11476787339) (lf 11476787339)) (node (lf 101166412513444) (lf 102266124582956) (lf 101166412513444) (lf 101166412513444)) (node (lf 133605092925651) (lf 97867675353126) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991998988336) (lf 1098981670956531760) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 130853629149326) (lf 138552290541646) (lf 130853629149326) (lf 130853629149326)) (node (lf 16711950489) (lf 114362497499206) (lf 16711950489) (lf 16711950489)) (node (lf 16577781943) (lf 945870278205522000) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 8043483061248158040088) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 14966636582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695248) (lf 1044912086612508684) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 9445872513900345000124)) (node (node (lf 6509830173) (lf 117658213859356) (lf 6509830173) (lf 6509830173)) (node (lf 7047094343) (lf 122608700719172) (lf 7047094343) (lf 7047094343)) (node (lf 7584161833) (lf 945846087204601892) (lf 7584161833) (lf 7584161833)) (lf 3408153))) (node (node (node (lf 95117487743109) (lf 3318163) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944579064430763) (lf 9298239971626505338924) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327135158341) (lf 108863060230186) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332435) (lf 1044950569250865200) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321931657349) (lf 6346382602065745772560) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 120960372670546) (lf 121510733373595) (lf 121510733373595)) (lf 17249018101)) (node (node (lf 51131384569877) (lf 100065759117336) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 16375513183) (lf 68723570860077) (lf 68723570860077)) (node (lf 1594336947366314084) (lf 846758097833033748) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2056439)) (node (node (lf 10773348923201055662084) (lf 9150359772062875484200) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 100949364644900102929465358) (lf 90169349013516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 7748569349845961801764) (lf 1925227) (lf 1925227)) (lf 3227941))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 125905424130181) (lf 7600842277067709333544) (lf 125905424130181) (lf 125905424130181)) (node (lf 131405666967751) (lf 103363488743436) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 945846088949710884) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 3490145) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 113261375242286) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045589) (lf 127554758180906) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 127550597431344) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822122132367603810436) (lf 6420223621556246741008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 133602945163411) (lf 123157785346106) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407790235) (lf 14764834908) (lf 138003407790235) (lf 138003407790235)) (lf 17249018089)) (node (node (lf 85837127663781805736280076) (lf 117657945423896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 122604942131212) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 990873288056373268) (lf 1990887) (lf 1990887)) (lf 1958111))) (node (node (node (lf 10000375941) (lf 3162419) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 116559507521576) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 103364025614356) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 882798990016774186) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 33538124849165) (lf 116560447045686) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416725) (lf 115460666966066) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 8117513251714218213436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429659287) (lf 95667175669776) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 131955757547606) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 7674584201973245181964) (lf 68725718556701) (lf 68725718556701)) (lf 16980598971)) (node (node (lf 121508719730829) (lf 6346436651858344083484) (lf 121508719730829) (lf 121508719730829)) (node (lf 17181409464) (lf 122605479493652) (lf 17181409464) (lf 17181409464)) (node (lf 15638241445) (lf 8117504222524730900500) (lf 15638241445) (lf 15638241445)) (lf 2105585))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 102266124582956) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 107763145932836) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 990885383758381098) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 61026184060967) (lf 1753174) (lf 61026184060967) (lf 61026184060967)) (node (lf 16577650839) (lf 127555966140476) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 9003002007648207601732) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349909) (lf 116557896908816) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297257) (lf 9298239996915272777818) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232471708) (lf 990868890009862156) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 114852675792889672121417788)) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 122610311200816) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 7748398213060121411620) (lf 16040911047) (lf 16040911047)) (lf 3408145))) (node (node (node (lf 1155085) (lf 3162451) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 111061815083046) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 1044942872669356080) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 5756068777307456864272) (lf 1220629) (lf 1220629)) (node (lf 26941189333009) (lf 119861129461846) (lf 26941189333009) (lf 26941189333009)) (node (lf 136354475983000) (lf 134153707094086) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710259515448) (lf 8560280157574954451026) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 92369177608216) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 14966816828) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305041) (lf 7748371182666264117268) (lf 15101305041) (lf 15101305041)) (lf 1056887)) (node (node (lf 10805813393) (lf 138548935098396) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1004417079669555274) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915945) (lf 828752498637864996) (lf 136904835915945) (lf 136904835915945)) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 100066832859176) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113813078204559) (lf 114358605185036) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 1044925280752042020) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 33538124898341) (lf 131953073193006) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416787) (lf 12348489776) (lf 16443416787) (lf 16443416787)) (node (lf 16846315699) (lf 8117504239017405317170) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848893111279748) (lf 8264898028930557345808) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 133053390676114) (lf 123159127523406) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956933029609626) (lf 16375513196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445854497302812360888)) (node (node (lf 121506572230805) (lf 138548666662936) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 122604942622732) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 7231952420594004721684) (lf 7315726437) (lf 7315726437)) (lf 8658067569))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 114359142055956) (lf 7583965201) (lf 7583965201)) (node (lf 7449927727) (lf 93465736511530) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854093) (lf 3506545) (lf 26939175854093) (lf 26939175854093)) (node (lf 90671650296583557193433100) (lf 131953610063926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 134704470204565) (lf 134152364916786) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 990895279363031100) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 1107986675685277846) (lf 131956025983066) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 738667311950757900) (lf 139103322218715) (lf 139103322218715)) (lf 16846250171)) (node (node (lf 8117414157133615939724) (lf 7822176177757792567324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221260487139332) (lf 1004423674189283364) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1099005867796758692) (lf 8560235087493820203028) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3219847))) (node (node (node (lf 5033271307) (lf 3375433) (lf 5033271307) (lf 5033271307)) (node (lf 57728186064937) (lf 117659287601196) (lf 57728186064937) (lf 57728186064937)) (node (lf 63228026216531) (lf 115459727441956) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722695761) (lf 990889780730806320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570256915) (lf 3391869) (lf 5570256915) (lf 5570256915)) (node (lf 91277957943849737030778894) (lf 2031736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150809) (lf 114362363281476) (lf 14430150809) (lf 14430150809)) (node (lf 16712130803) (lf 9003002008747719229510) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302635278484) (lf 138548129792016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 14966423564) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 828739304498331660) (lf 778327) (lf 778327)) (lf 139105067049149)) (node (node (lf 1237135) (lf 117658213859356) (lf 1237135) (lf 1237135)) (node (lf 126458200178887) (lf 1004410481391730744) (lf 126458200178887) (lf 126458200178887)) (node (lf 15503777959) (lf 9002776810074652622884) (lf 15503777959) (lf 15503777959)) (lf 3522833))) (node (node (node (lf 80999653353768227677749252) (lf 3342675) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 138550008840236) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089988771796639890) (lf 127554489745446) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140753663492304) (lf 1044946171204288560) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10182981046451145187346) (lf 6715299469142098378768) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 62125695672361) (lf 131956025983066) (lf 62125695672361) (lf 62125695672361)) (node (lf 67626206978131) (lf 13556875338) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554793) (lf 1099005860212736104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 94568200896536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260044443) (lf 14966980688) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101206689) (lf 9002749779680795328532) (lf 15101206689) (lf 15101206689)) (lf 909407)) (node (node (lf 1319065) (lf 94569274638376) (lf 1319065) (lf 1319065)) (node (lf 129207314800843) (lf 1099000918181838922) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 7748515306650433257508) (lf 136905372803241) (lf 136905372803241)) (lf 3522845)))) (node (node (node (node (lf 80273610948740) (lf 3375405) (lf 80273610948740) (lf 80273610948740)) (node (lf 30239724216359) (lf 116559507521576) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 9396125708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 945847186716229670) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301985295) (lf 3211625) (lf 5301985295) (lf 5301985295)) (node (lf 59927477723179) (lf 116559910174766) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785941) (lf 13556596784) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867109) (lf 936849884811231288) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 94567664025616) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 117661971955796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 7674512144379207122956) (lf 68725987057755) (lf 68725987057755)) (lf 8389615707)) (node (node (lf 88521223348365) (lf 117657945423896) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 122605479002132) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852630117) (lf 8560136008302017871892) (lf 7852630117) (lf 7852630117)) (lf 8657969249))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981128999046) (lf 8855446054063609479208) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132505178595473) (lf 9932996628) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 9002839863767970807850) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389090458612408334) (lf 3309941) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 103915460010125) (lf 116560715481146) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 127555697705016) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 8560199085085080240196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1261025489527685140) (lf 117657408552976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218709) (lf 6936741460621285212172) (lf 139103322218709) (lf 139103322218709)) (lf 68727732084829)) (node (node (lf 516129) (lf 94568469331996) (lf 516129) (lf 516129)) (node (lf 15302434948) (lf 122606955397162) (lf 15302434948) (lf 15302434948)) (node (lf 7047274567) (lf 1044916484659019796) (lf 7047274567) (lf 7047274567)) (lf 3318163))) (node (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402149) (lf 138550008840236) (lf 128104447402149) (lf 128104447402149)) (node (lf 12470512453668838203410) (lf 134151425392676) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129454063665) (lf 990895278289027120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 119860592590926) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950549) (lf 13154222148) (lf 16711950549) (lf 16711950549)) (node (lf 16577880279) (lf 9002956974950468698186) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 9298239956233342550032) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 11006369828) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 7748569336651822268428) (lf 1827031) (lf 1827031)) (lf 139104664395965)) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 1004413780731969604) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642341) (lf 882795691481890852) (lf 66528037642341) (lf 66528037642341)) (lf 3293461))) (node (node (node (lf 95117487743115) (lf 3490139) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816082649227) (lf 9298140892434703007788) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 101166478721066) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 114356457701424) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 9150269686876188377104) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126824) (lf 138554572243056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 138003542139091) (lf 127557308317776) (lf 138003542139091) (lf 138003542139091)) (lf 136905775456441)) (node (node (lf 18143888187405) (lf 6715398552731947221016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486385306) (lf 15571083368) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876647) (lf 9002758786880050085908) (lf 876647) (lf 876647)) (lf 2105591)) (node (node (lf 1351717) (lf 7895981175048344272936) (lf 1351717) (lf 1351717)) (node (lf 128657491845258) (lf 122609640243282) (lf 128657491845258) (lf 128657491845258)) (node (lf 1117020816129425576) (lf 9002893903664964468772) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490079)))) (node (node (node (node (lf 4630618117) (lf 3522863) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192706764806) (lf 138549740404776) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223439) (lf 93468420816916) (lf 6510223439) (lf 6510223439)) (node (lf 13429734148749317144620) (lf 9002893904764476096550) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892722831) (lf 3309933) (lf 13892722831) (lf 13892722831)) (node (lf 59926672416805) (lf 8855446057362144362542) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 15570108464) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681428) (lf 1044936275868319800) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5838921751) (lf 7600833256674315042832) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 136353669906516) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 738667307924226060) (lf 68725718605853) (lf 68725718605853)) (lf 8255135803)) (node (node (lf 121508719763613) (lf 9298140881439586730008) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685090977) (lf 1004413777510744084) (lf 12685090977) (lf 12685090977)) (node (lf 7852564517) (lf 8560172037099036901396) (lf 7852564517) (lf 7852564517)) (lf 2105597))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174565) (lf 95669054717996) (lf 31338833174565) (lf 31338833174565)) (node (lf 131955422773392) (lf 11006246948) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911055) (lf 891806191956049962) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233932) (lf 3408249) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103365704188044) (lf 131953878499386) (lf 103365704188044) (lf 103365704188044)) (node (lf 16577650899) (lf 108864268189756) (lf 16577650899) (lf 16577650899)) (node (lf 1135043461982748884) (lf 8117513256112264724548) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1261038684137005076) (lf 138548129792016) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12416639145) (lf 138555109113976) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 828739301008605196) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 68727329366077)) (node (node (lf 86441664369572614215221262) (lf 9297933718055750565916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 122608163455024) (lf 5839118407) (lf 5839118407)) (node (lf 16040927463) (lf 765702099828031524) (lf 16040927463) (lf 16040927463)) (lf 3178765))) (node (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 127554691580068) (lf 8855274919476792344620) (lf 127554691580068) (lf 127554691580068)) (node (lf 118211795902611) (lf 101166210285606) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991730552880) (lf 891820483057057840) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 130853629116558) (lf 117661971955796) (lf 130853629116558) (lf 130853629116558)) (node (lf 136354475983060) (lf 115462009143366) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577650871) (lf 9002956978249003581520) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 8264843990133075312664) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 14966669354) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 1098955282677858316) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1153060609606779068)) (node (node (lf 2214797329) (lf 119857237147676) (lf 2214797329) (lf 2214797329)) (node (lf 7047094341) (lf 1099000917779185732) (lf 7047094341) (lf 7047094341)) (node (lf 8121032745) (lf 990882084149395492) (lf 8121032745) (lf 8121032745)) (lf 3424537))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053937981860438154) (lf 9298276000423524368428) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 46734814781461) (lf 111062083518506) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 1098993765584617520) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525703317) (lf 85771570872336) (lf 117108525703317) (lf 117108525703317)) (node (lf 1378164161762451474) (lf 8265069186607118663734) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138003542139035) (lf 127557442535506) (lf 138003542139035) (lf 138003542139035)) (lf 141303956283577)) (node (node (lf 51131384569869) (lf 102264782405656) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 16376389748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 882786895388868628) (lf 1892581) (lf 1892581)) (lf 2056431)) (node (node (lf 1315106069458231300) (lf 9297933724652820332584) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 100949364644900102929432590) (lf 91268860657676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 8117504231320823922724) (lf 7449976939) (lf 7449976939)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p35114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a60f6814ea08341046f78d6308f637c22b2c54b0ac9419e2ab855309bd41962e285f6a0c718d4319858aa0c3220c460c8c31181417e2a581dd0a46158282ec07f0361416e6638c1502f230d282cd05920b605f40bf8bfaa0b730cc0bc8c12a0b3309c603817b1989083e2d6820e9dd336d4763847f1dd1388e3bb877d0eb1387e3cd875a9aef35dc711847f1c3d415e7358d8d08fe39fa82ac6110b15414e0e081c9029d205641f881483a3071c0e8814ea0a30364238504f8aae154c271504d8aaa155c235504b8b9a17243c4504983ca053a823c2a3055a347a822c0d908dd410e3938374a08341046b384771ad14106242847f1c093eae3cd8faaa07f1e7c1d4503d8b860f4a81dc5c5046540e604882cca06f05840d750358c220194140502783d20e926aac5ab042534de813902e9a6734cc69d8d37051a355269dcef3051234ea699cd331a820a5c6a5503385b640c6320863d0b1540be026826c901b0a64406502d8f520eb2815c25520530cbc11c50279e7a1efa812cc8f01623012811c02d020940865978b3d0a2e2cd280fcc7119420914685501d8f1e1d1280dc6830d0e0de280cc01f2021405e341868706e54056029826ca0270adc80150118b320eba406c5990c0a013400f826d101a0eba424c87d1091403e2d68031042140362d586b6a017032401084811ee640267b680f08faf21f43eb50078052082a802c33d0d41400e0148212a0031d5c24f86b89f3b05ec7bb8f9d1fff212c3ecc83f0fb1083e018820e9ffb33f4684847d19a53fee7fd848708f6340a7fdccfd090234227fcc5850b0e1cca7fbc5810b061cca78ec5cf1e393fd63d481f507513fce3cf875e9fe31ea40fa83aa914f233c46888a69fdf0e4c7f6c79f07553fae31686170cb93fa60f883aa8ec701fc03c8763007e005a7f3c5970e7e188a7f2c59b0c0a01347c4826b1fc73cf43fc4fe1999e19546494fdf904e1f427eec7210f321e227edc5590aae0f5a7ecc1f301191c2637b87090f113f5e029826a904f23244134ecb94d2185c59c4ebd805a08426facdf50b3e166c7654df59bea165c6fb4ebb9d7a3aec2ce8ee49d7b165c2cc8ebc9fab038c239431987360c627e9c5a7041d3f4602080a907ad3f3e1598fcd8052083a7e5c05b07e53f260b1815f07e53f1e2ab8f25002e05740ea4fc5886210944a2481991b620627e1c8811f8323443f447218e461c842c54fbf8a32299a7dec1f1011b02740614089811200340464fbb80b60fd27dcc7a306860eb2062c1f10189105e2ac80a9082d3ede02d83f69f6b1ca4230850c910f22244434fb383e2030a7d8c3910eb53ebe38f815906b53eb63978fab8c661e227d4c5550e621e227d3c02f076d3e96357875c9f4707d41d64fa18d22038c1864f9f813a06ce0f880bc836306c40e081b29f3b122406380f29f3718e43354f998e4e1e227cbc79b0eb13e5644d87fc9f2721c446d87da9f231cf43114f8f8afe0f4a7c6c57d113223244464f8b8e7a121c3514f89803a0aac1004f878c06187a7c2c6050532187a7c1c36503a93e06422889b9176226a7bdc73f0d4520367bd880c9eff226430f47b38f6622d43514f7d8dbe04c4197485590aa3dee46488429ef3191c21f4f778b3a008c24483ae9eeb120406480f29ee7167c1004f7183ba06fc2b087f111b621fa3e3c0b7119e23443e34f6f81e63db63ff87d591461f5237dc85511921efa377c6ef0df61e227b5c1190d8a3da609e8f678dd63d963f1888911893d8e25381089ec318dc3354f5f838a070c16f878306613d7631c82de9eb70e6c08b86c706363d66375882f11b622f2087c5a704190426087800f02113d567aa8f57853e0a7460b4f5597fa0a9462a4f5380b2020a7a8c5f11e9f1bd438387889e9b171412c86258646188602182368ae718942b986208cdf19bc0a381048cdf3d1c0ea8141020919a633487790cdd3d2e30186229e93184403283f49e8f035406981d49e8b095410544178c86105a7a1c5590c86106a6e4c2971b911d8e0c5819700f207540698f428ec31d843ba87629e87021400b818b032e3bf27a0c045002d3cfe79281d49013156420b47b98f722022426c8c910a91eb63d6884c9e7b23244064897824e0752435c7b310d51ebe3d788969e7712941da4f398b5a0eda79bc7b710253cd63118f3390aa232444c4f318c46187c3c7865e900f232c40344af8b5212ba42dc5a5076d12be25783b88f6f1edc42d480f900e232c4074f2f8f261b9a796c4a5077120164648804905320a4408c8bb10213cae06c849102193ca644287cb915a1f2a793c1e700f606aa792c12b025e005a791c12d0252005a790c555013e026c00b84630a1a142c30683f49e3f048c09080169e3b011c11b4f1b870a3c660f483aa9e2f20dc46d88cc8d7f035c18646b98d7e160c35c4f159e2634cc1558e2e9e270a7c14e82871a7536fe68f8de3053236fa788ce131bca0a946984f0f85560a7c6a64e9f8cae195474f4f0d82be058c1fb4f0b838a072c0d74f098b0e0c1411c42758eea09d41bb4f078eea05841ba4f039e063c162158421161d3c0e59a842d12953c063bd8eff807e3bf602181d49df7095415f4ef98ef61dd40b6850c877700ac1dd4ef7804e043277acef5183600745fd4ef5803600845fe4ef3855a0a8c14b8d329de30a5c15182a91b7d) (ReplayFast.packedGroup 6 0x3cc61c191288c531efc3e087f5113e18a479885b5111942fe05490bea2eb1f0c4255173842a174c131517181f6138a8b7c1eb223d45b6856909aa2d7072c061516982da0dd28b3c5ab04194596105820d001a458e2c0827ea2c321cc441515f812602d2895c79b1f3544a6895826f075607040e29128a2bb07141d5515b90fe15928acc5a70bed455e3d38fe89f8f01ec7e3512382aa448a8aac07f1f3d454e0ae815f002d448e1bf9122a2a3045c09e4fed83e23fb28a7c7cf10a54536193830ca2971f2c3f3514982ba03ec0d651478aca422c09f51458c46450e3e188a0a28344f4222513f8dae1e22345c68b0f1144f60f4913b8f4e0eaa89cc631059540de0f49036a26f00b410951358c1e0a0a899c1db225e44c61bf86caa25f14943c88562a25b1e7c83c512b84de1dd43bc837703964382894d0e1224f1dfc1bb512582aa448e38c835ca2433e841ba511f8f4a15c244bc557112d21464288884a23b03f407b8016a23702a421e511984d20d7288bc88f222b21cc25d51138f5243ca888c1e3221f1594845813ca21b00ac1da510b842a097a884c2d905be18f414051078fbe1f22882c1552207061c7e088810abd4406401884aa1ff20643e250fd83da43a487dc1cf029d43e603e80c4a1ef025c1ff50f58e621442879c1ef06960eb2878c07d00ee005a877c5110a1e116c2a350ed856e0312875c3bf0d9a3c8608f84ba8d971c640aa83990a4a1e440ee854b10fe220441b8fc1116a0d741ad8185030e1d1c3a28f21009a181433c80c70c3e226479e88270fea09ac17f86cb0c5e2232874c1ed0179439e007830ca1cb009c04250e38136030a870c26f05b9437e3f590dd8fbe04e246bc7ef11ad436e04f80c2a1b309fc1bc50afa15e158a86bc5c5046943560b1850ea18b173c1ea48df8b360aac7c48f950c452296862865c83771c6446f862d04d2229440c883703760b2a869c16d0e62143a868c09d05b9433e7e18186a19b027484350cb8b4617da864c05b01151f767e087dca18f0cd41d650c5a1821592861c73d194106ee0dd835ca183221c4575039a07202da85fc64305b942f62e185f6a177099c03382baa173324c6518489184142de15b9006a16b16941d950b3816e40e432f50b181261eea857c747215b22d444050ab90921fc240ac8150fe542a601690a78b4e0842852c88d10fd428e3dd887ea14307a41d6509f80121fc284ec1ef0759411e0df8890a0731f3c458502b914615f27f5c093016d3f9631b866c9faf1e447d5c52521353e9623e8d7e9f3b306c2408c569f23300c650829918e93e2e31c82da907b20f44454f7381c61a441874f71994216646494f5b8016004c0864f218e8a165c3a347e983ba1fa23b1c0270ec534ee04c8f2091cb40ac11a48e38a963dc2470c2a11a7515863ca856091bf1e3c7f548dd8b2e3e2a46dc59f1ef523662cb8f9091a30cec7ad48cf8e463eaa465c2a9208d23261ce903891870aac7f248bb80463e72456c6071fad22263d3866a90fb1e947d1487780423dca420c7991f490b2e1ce82ca8ac7152c2b1431b87360c6a166c39d05990c5e1cd8316859f0e7416744f38a9a13ca1fec55107f920f6420883c906b210441a481f9082207a3f2c8410fc91f3e42087ce837f22240df47ed91121fb2432c88910c920fe44488768f9b22243e647e391121f8a0adc83f02b5200e41f88028f8720fc3e1482d907e20b2004c87d001121ee43e887a8f8321f43e0486d90fa21b23dac8ad0f6922ae45688aa90c722b44314851915a2142439c8c310e522d646888ce9073234441c488d91b622323ddc8db0f7521c646d887090bf236c42f483791b620da417c8db105d228e45188b490f3228c43c48579176215a412c8bb1049208e46588228feb23243fa47ab91921eaa433c8c910cd1dce4708772912b23943b9489391ba1dca448c8e30ee5223e46f8772911b23643b9457d912215f23fbc88f0af91fd6446857c8fe722542be47f1912615f20dfc7f7037d1f9e3fa81be8f7b1fcc0df47bb8fe206fa0adc7e702b500f63dd803c8f6b1ef401e40098f6a00223d8c7b100111eae3d5800886b30e641ac435b87320d6a1aec39906b912e62a784b88977153c25d43ff8aa20ffa84dc54b0ac115762a5855c8abf152c2af509983ea40b280ac60720293f563488fd49f13166c7c44faf87323eba7dac5551f69425e01583b69e5b16947964f45805a3d1279dc02f1e75106e2ac841a8a13155428444158ab21052209c559082510662ac84188993155c26445118aaa1442286c5550a19142e2aa850a8a1f155428745718aa615c284ac5ab1d793fbe0f48feea12700ac42d44af805e12ba848c5a30d6d423e061803f04691fa62a58561110223443f4839902aa3dc40c3808f00ce02f2846c1392117220c3efc8c30fbd422611882370b920b72843c63905b942162d185f32107161c35b480b9186202a43ac88910e920c64618830a10300fc0ea507f8c72199a83ec1ed018535de42488b69ae735cc6bb507b8942042283cc1ef075541de3eb88b685af1e2416b81d4a0eb011c2e783d69c37029405080169aeb361c72b81791a8d09d60b482749ae735cc6ba84891c3535ce240847d1ae541ce04e8f5ca0e305540c24ebf89023afa837c48909023b02836c7950a46417c835c1dd111606143f7c8410fdd)) (q (ReplayFast.packedGroup 6 0x5c40bb81730a8e06fc39a864880df03b40378135015a1854222404b9f121ff444d87f910ce0aac064804b19f64a7c67883f709d6116425983d507870f74673404b9f121fec3d787fd113620043e087d70ff2219c42682ab16f62dfc5be80c90ace3de467883f707ea13ec200840309d6339c22c85b7096e12d425987f509be13842ff86010dc604d4076817102ee05cc2a387990f121be465d824d0bc20f0c32687ab1122012c0df52a98ace10ea7bcc603252e1a747bc861e8c931874326864911211a7602780708aef15dc61a461589d24a843d087888aef30dc60d8c3917f60aac33b847918663e243fc87ff0ffa1fec42688a311361ebc34e85770c8e193c617856708760fec94b8615185915de2c685768d3b092c61046158b1a193c6179289185616dc3fa86150bb21a72953c14d254b05140ea45778ae6187c34c8576a54714f40b18546a54313a436984e0a53f180c94ec64f0c3d4a6e1af830ea52f013c94b529982e2487a94bc60307d53dee7bd8179116e1f5c7ba52958c0a0a648175293886a0f4a948c80703f94a3e09a84e0a51b40247c4528b8dbe46ea944c5810afe10041e9928780220fd2942c02504013cd602786031e6a0faa941c01d18114a06013810d24ff00540454807900e1fea828c4f520a149f6446927b917a1baa93cc015010d49de2cf867903fe0bfc41387f8a4eb1c14800527381a219fc22b5271a45e2242937c007060149b638286baa4d71c1435c482d860220b43f95269894245da933c6050c3d49960088086a4c7003c00a8084a4c30ebc7c0861e9ef7120433b8f7aa4bf0aac0fe525d89da0fb292dcf950c3d4966039851f1e95495e92b87f8a4ab495444f5257909a0faa92ac7c12485494e3a1922aa4a31624141524f8e0217c240ac607102a4052926c57f2005492e08c91b71ecb3d9409c52498b121ada923c30b0612161c0098238a48b01641415243809a01c2920c567088948fe3088065050548f68ff88dca4771fd491cc7f903f548de30287f4a46b095475e52338b0a0fd2918c35b202948be2a88097037d3de61fd80ad1ef148b62e78047047148ae2cd82011f2a3d2a914c0110109489e3fc88010ffa21343e0889b07d601c4214861ea44b12f41ea522388023d22910c0530c0e0fb290fc04f00e548762d483b2895316a4254521b8d0a1ad2254c4a907753cb60178f2ca433226c30e481f903e225290bc4370185485601892138b5a0ee2802c679018e484c17f882b104e1f5c459900501e1484e19b833901e241dc35052118ca2187a907c04d00e548362d186baa417016413d45778aee1782904c02101e23db40ff5045897a4112903c4bd240b170c1ea520381b2042a900c2010d4247fe45187fea3fb3ca48ec51fb8b5608428fcc3990e3222328fbd10103f935ee01280211af511a62c383d308d213228fac7a721e547ce3d085ef0ccd1a2e347868aa3e31c643a351ef8ace10f20fcc02103f147b63d281f3087215c28f5c6ab0d6640c28f4c2dd05be09cc112858aa3cf1ddc3c1866687fb078c04983fd0ac947960f783a49e83075406e8f40a3c705b4398850ca15b1e4485651e18132026c00b51df82aa1c641ad517f83ea45fa8eec6dd0665476e1c783aaa2bf078c213915ea3b3078c2168564a3af1b3408f831aa3ab07c48e3c34d238d474e16f91090ef23c6a8e8c38104d2449252fc38106fe297a8e7c1170fd147362928186a397046436284b8a39346a404551c78f460eb2598c517166147166478cb70496310a8e1c883110a230445586eb0eda1962445c5651a9220d641a888aa383123c26450cf83ba055c28c90cf2135038619d80e09ba720dc8924d498676045c363831a9a7f34fc15582a51bc134fe6a4829f1a5934866e98d3f053e34826e9c2ab054a374a8dfcd4f053a379a765ce0f1d0e0a746ae49bf9d962cd243ac6c5236e231444388750aca06d425c49b9937229dc28c89be9373145c29289b8a37b0e6438c862b111946ee09884c892c3145c4b051b983c204f28dbc6c50dcd038608b91ae81bb038406e81d4a36b116c27351b3854a382a8d8c41b087546be3ca910f83c2443a8d6c00b0022022a8d5c33f10f946a60b081d4a34f14c42b851a582c20dda8a6c7750cd53c26784914ca347190c0548418a307047c8c151a184fe017402c80c0a33f20dc1ae4b37929a2cdc2188b3a8bf71a1c35d45f98bf215fc2fd514b8126076c213912f1e5202d286fc3d508354376052822d05bd428e07c8101002d3be63ba8ef88f7b452c05a41818a9604648518564815f05541cc81db21be060405790dd0f7946568ca81670611467621f91878c86461a8cacfa1232a0c2a8cdc60f0501466638b87468313437c0c4517da2fa06128cbcb370a4a27928cac68f0a190ff61fe886390c622128c9c52103c242b28c8c0d7061142b684d90ad0e89463e41a8894a31b11cc25850af8f2242ba8c5c2df044608b41a851899c360b7a8c3c0a905bd46160b081aca163045c85851838d9a0c6220bc417206a42fa8bcc0130209445608b813d02aa45e23eec7dd0301218688a8860a303059c0ea517f8f5215c2890c33f075a1ddc3bc912091af235c0c3517d8fda20ea40dc839103545ee88380b2a2f31f7c3de517782960422894c0270105448611082df039e0cc277cc16d22423be2129c80b04a5) (q (ReplayFast.packedGroup 6 0x2caa364c5570aaa2b9c28c89ce8d8700b46aa46a18cca158a33ec3950ebd1996860865e8c930f441e7862f801615fc1db461581b211ca2f0c77b038e0eaa2ddc5570aaa0f1a279c0d720451166342904c878f03642364357834a1502164ca6f14d2145c53341778c0605ce2cc9260819f07bc1a783ac812b011c862406f8a96148434c856120c21b9a01ec95d12c2257a01cc79b1f3100de063867901e23f7c18040098af219f401c8009006200bc60d80c90cee11d400c800d007a312c1fb84eb08ae21bc3ec8036807b00c40178c1b08ea00641ab40379eea05ec3d84009807219f433b857908ea00642cf803d012a116406782fd006e002414888770ff220043ff8f3d10ce1f5c45184571eea1a8c350817302f61e3438b874711aa233441f8837246213ca01bc59f0cee11d400c800d1f12193415587f910021ff40bd884d10ce1f0444d845709d60fdc24e8ceb1ef219ec67a4009803200f433e859f0af211d404a84590cee01bc43b900b0ff220043ff88670fae228c22b84551eea1a8c350854d023205dc0b9817b0f1a1c5c362874711a62354439883f097613cc0278009006e06fc24e8b7280df033c00c803d0cfa167c2bc8475012a116401c802b005e0034142806f05921f5c7ba877305020d7c24e90588593167c40086650bc23322067c019007a19f42bc8095001a033c15582c900df0aac037435b86a60a02164c49d1a0d033e00c859f08ea116433b887720161fe440087ff100a209c43387d71146115c22a8f750d461a842a6811902ee05cc0bd87170f1a1b14067830105fe0e6419d8f6b027a1f6c417883710e21eec44691d7224a12ec16485bb0482047601d821c819f12746544095807a19f42cf80390cee15e423a802f0032003404a829d1841025610087f910ce115c27583f7185a13b404a403d807219f42bc800d005e19dc06480d11846167c00c803d04021ffc45184750b3e1a8c61b873d012900f614282a70522309c2f08c1e807319f42bc8031005e17f406780390192306c616803d0ff221341e08095893a30ca01cc5790cfa033c33b8475006200bc00c800b0072306c616859f009e02543fc803c812b16142fe88670fea1eac22a84b3078e185201ecf89186d00e62bc867d019e11d40188019012a19f42bc80390bfa19dc23a80190b3e116401e8f890c9a4a343fc87ff02ee209c43387f511460c0417f845708aa1a8c350871f023e0cec2a68739027a1b246e987da807b19f42cf8579007217f433b8475003218bc43b900b0ff220043ff882710ce1fd43eb88a305fe11547ba86a30d420cec08e81770f1a16dc7b540398c920d6c2cf803d019e16142fe867708ea00e400c886f11721fcc22a86a10dc604742db83c70d8607fc11d85f71a151b0e3fc87ab009e33ba08ec00b0b0a12cc1ea80cf08ea006466d87af023919261ad803d100621dc317c29d19410d6e01880cf0bfa19dc625835b10d2215c3d883c1809e49721adc4750062115c27687b0812b0d5c625403d8b2e17f433b803d012a1fd201ec03d0032165c7bd85890062003c3fc821b187a310494d8c4486af1ebc3d8421b855621da04ac019019e161433b84750016219c22a84b307aa02543d583c719b6192408ec49d19c1025602783c119b500f600c85971ef617f433b84750532025401e87f4812b0a642fe87f910ee025201ec04d1e7a40bc01e826a819f17f433b8475006200bc00c800b0c220d5c17e80cf1836315461e80c90b2e0a640268f7b0fa240bc1358095007a1fd204ac03111321f4a01ec8670f56115c22a811d012a086c1e38faf107200f2067c35705fa006401784750c2217f433b859f0f6a199406480cf0ff21ffc5a98b51186e307c79e87f511460aac46d88c3205e1a8c350862f0e321e34361889310720d6a1abc02f06ae1ed406880c918451ed623a859f0016006433b86110cca1ffc45186a10d461e343fe889b0bfa1fe43fa88670b0a115c22a854d09661c5c1ea87d5055623643648773893a3212364c6c9009a230c3d5839d0c5e047404a821b078e1ed43b947d59912339402683c70f5519967c48201052232221abc00b003200bc01884750c2217f433b8b5918362d5c62a8c3d188203242cb8299009a1f541ab87d104d6199444d87d391b21ec624e8c508ccb032433b88690fa61fdc3d884551eea047404a821b078e05dc33247d18b0a17f4409881110da00243fb845509660f1c3e847d5860220a494a47d187aa312233ec019005e30e4064803118ae15e423a8d0f0cfa19323d7c04f019205ec27680f30fa2213443383ed0f5b15ec22b467d82f61274684467b809e180c9134459854e1162332c7b50fcd19367b78f888c93120433b80c902f613b47ba845710ce1f4230ac3d518551806436882a8bff1e0c33244b7888e144c25b45e186be0a022bcc039076515de3928508896f142425ac4ed163111660bc8f6f04010f2613f83b18b0a08d2037c4810cee03240bd8f750fa21f5443387ff08ae21dc27584ed052233bc644804b8c220fda01cc02b006200bc00c800d0016111c2bf858d0b0216a41d885a5158a15dc24080c91a1a343c7fd8f9d16fa2dfc60c8b7b05563e243fc88010ffa1eb442687d70f82226c025857b0af219ec225867d253a33ec2b38f7919e20fdc1fa84fb0802100c1fd8ce70792001401c803700de) (ReplayFast.packedGroup 6 0x2e1c5c182c30ca22a6c28b8a9e878b0c341bc41d1823600045bb87870ef6071c33381d10956126c1e2844d1719126e3bd81c70aaa2d1c3288b8f089b0adc1d543c589560a142ab85550b6619445c7844d056e0acc79c8bd317762fb42dd8fd509360f145e68bdd0ce20d542c988148b67154c2aa902089570a142aa8559170e2f245e382b70566163c5df8bb709563f2c5e144ab8c0a3d2c02988991e7a213480a83ed06aa13b45de87d5178907463c3877b0cce2ddc3d78f45226e16042c183c516ea074c3c382df0aa615542ac83f103a212ac2d985bb97da13b45fb44ab94ee2d1c1728a9c83a315545e184ab1789046e0008b770f021dec2ab85550ab22e0408d8ba7174a163c2dd8ba90eb21cf47e58b9f0c062ccc2768ba31faa2e6433c87f711360742225c44b13d516ee5d28ba700022e045bb87870f021dec2a9855510220adc3af8b970cce16ce3289020895713b45994459891e1162000c00116a9113e24a845880032ddc000844f095513c63f78894895712ac5b444ad8e7a1a6a255c3db0fa62daa227c4a5105111362ab85590b7216dc278444b968e14645a4435788762e8201ac605242100065bb85530aaa00d45aa8001003a2d8c14e835710021f04250844b17da4a6429f444b96ee165400e829d06ae2db4301804f089616cc23a84ab095a16ea1f3c0d702090d5e00e8595053a092c0fe4001806a2d541ab8b7908962ddc3c3877b0cce12845b8800116b6006490940018b1e007c000855717ae2f041f386030ca20a949088899109a1fd41f68677089e11345ef84ad168112de21d8be686af2de45aa803516ee0d5c25b8475095612b45f78bcb17be19441528176896f12dc3bd81c70baa11445e545d58c06013c2c785530aaa0a94908889f0f8218a225bc77b038e2fbc228c4b707550d5e3c3877b0cce2ddc2c7803516aa112c2ea861506ae2fa42288bad178619dc016865124262f5c23e8a73075e210c42287f5113618142b98bb90e7e0ac45e8435796ee163c2a985550c0619f43e188a10c463f9c908873506ae2efa33ec04f0aa61554314c07302e214fa30ac5d516aa00d42a98555054a0ab45df81a50a7d175601a84a116a916ee3fc880110920ebc5ec8bdf07ce19dc3fa45b5909a4a5a2d9c5530aaa20043fe87c1113601cc31185b182e21cd42a044f197ca41d45da44b7834a154c2aa84ad10d912661ef8b6e8897125c2dd4395854a2e5a0e8c61b0ca22e5a01ac03516a9046e2ab85590b7216dc5ca9075173900d601a811b094a074208dcb75006a2ddc5ab811b0b26007c1ca844b17d22fbc23b8677075e210c3fa84518aae15642dc85b7176641d45f0444b96ee164c225801f08ee0f0442a83ae88972d5c5b844498fb604f21cacb6d0c062de208dcb770aa6155c5eb8bdf02361b8c3728395179d0f9e2ab85590b7216dc5d8907517a9046e5ef8b5717b22ddc027859108f213b433b8b4b0a921124229845702360f9c1e088590f6e228c3f8869b0b6616d42db87370e76445a224c86910ae0fb41f3c60317b90f162ab85550c290e560a584e683a31dec3c28b2b188100d624c81d1095e19f41ca8bdb003e2ddc2c9845917ea013c2ab85550ab2112458b8b1916120ebc227845107ce210c3d587f5006a0f142d84449896e007c5bb859308b22fd402787870ef6154c2ab8bf9089613c4224844d164a17543338b268bab180c5a685530a921564323864f0f2e19445f9855d088221fc44280ad115618a434e444b8c06164c2ab855516460fb4225884d0f6e22643f885d50c3d12de14286c3175e0aac5fc43958cfa1e041ca84b7172514762a985550a3a257a5c9c45916e112de23b84b6872b116403387810aa6071c0e6855517b213b425b8b2d0a42148c59989df035e0e545ee8a670d860aac5d5465da182197233ecbed08b22fa45f58bd708ee1e043bd85530aaa3e7458c8b1b14c6145c28c8b210cfa276a0e8c1d11881257e2918b2c8933129c5d28b9f174e013c23a8b770aae15542c7860312be2e8c24c8685173611cc00f83af001e210c4258845109a1f0c44d83ed1f320a141558d551725257e301847516ee0f044268843113240645cd85a917c60a14155895f17252f8e301858f24222e5a2d8c5b11fb62f8a7d7c0d7061d3e7614282ab0d862eb27ccc04f24b13dee2d092849ed7483c8ba90109e7315542ac8fca9ba7230444747b18cee1ec47ba4b51893a2d42654c5530ab2199c21d4c8588da413400985871fb531062a9855709c12df60f0879521362dee83086ea907f05c441f4b738942413a5acc2b710212d5e24885ba96a716041404b518f021dec2a985550a7a14fc0d3875a9657052c387906687d3180c27683e883a30744382906693471ecc423499f9596272428c8ac8933b003c2364961893a0eca24dc49b0b75257e018821292bb0ebc880928491b3004447248d58aa6155429e48d38e7e295a461c5550ab20fe6032861107f121b63ab8540907f1cd42a1482b80623ce2414c5550ab20fcc1f8800d0b020ee2409c8c10dd520462d590028fcf154c2ab86e309cd1f562ab85551fa91f4e2ab85550ab20f3c1e8858500220fe23e8c02523ee0eba3dac7810ef61d641c886c28f6341dc351403d807a1ec44ce8525133d1ec628c851f13451ebe3bd81c707591dce04b91388e8f155c2aa8b230a2e)))) (q (q (ReplayFast.packedGroup 6 0x4292491c92305d6290a7ceca3b05d6245a7b7cecb1e972a7c02c83850115370e0d081051aa70054041418983b2062253fc1a70111246e06e847291a71de448d8dc311a60e9a53ecb7b0ac924962018f4891a7249446948fd85e623f252dc5810afe34ec05e8b4b013a19124ffc49f09d124962d585a318a5234e3bf87790eb6234c4ff82a314fa1dfc3bc875b11a627fc49282a3066a1954329834d1fe20eac19f81d71aa629fc53c8a5b1027204c2b24f458d8e1baa409c8830d8e204a492c2a3124a29f66a98a7c924b0a8c3bc89251aa71cfc62b49ff91a627fc6a98cde9c7340f400580452391354e3bc83ab1e3207c404449ff94aa1de432a8de91fe20eac0f88444924b3fa449248d38efe1de43ad85830b02169c7a588d3054a0a8c1468d531e8a38e2469c77f0ef21d6c4ff88d31edd3e6683085649edf169c6864f4b8b4e3d2c15282a3200e354a7a5c5a70ef20eac0f889ff1a1a1cfc4928a7c93ff169c663492593fe0bcc4924f4580b22a7c3bf877907563c6419f81c103e2020c87383749e731e4c32c4f098d8e49f26e1c91b1b86315232cc6c70cb21bac46088a89d97027416c48ab910a22ac32c4ded8e1a17e26e1c5a71a15246e3bc891b074d36ce4fd85d913f9338e169864497e302740f380c29237246c3288acc9237246c2e9858114922fc42d58ded19be0a246e6805904fe0b4c12f4bf19492246c2e985810efe1de43ad8ce31bda337c2d782891b9a2a7c5f8825e99c7081c6d98ce31a4633246dec2a1182d338e3bc8cc919c6195c67c4db38b023324150828919122a7c60b4c8580b2021a5f8c77f00562fc46424d3b8382072c05e4d238b0616043bf8787190a016413f808b010e0b540b080bb06ea46a418f80db061932161bb91a502d2022a48dc91b190a1944517824514aa0a8c1468dbd17de370a642c91b18a906a60f381a89237246c3288c85054629aa642c91b0ca232141528a2f048a31845f790071a6532163288a5497d7100c7dd491b8efe1de42d5875b123633245f582ef19c52fae3bc8ce30ef23c64642491b999227bc2e9901f0efe1de42d5875b13de2fac48d43018cf2031c1804beb8b0616043bf8bef17d60ddc18e80df0619338e57b83811e32275266fccdf05460a846974cdf9a460a946f64bef8b0215fc5f74c8585e20eac0f88913070223ea5fcc02d04152fd6079800700e52fce0f380bc912b031c44a4bf185a612d25f7c2d3046a004413f4beb8efe0dcc1ba82d317d3018413f4a5f85a609f248dc3ab1e32297c17981f111fa246c1bf892494bf26f452f8a7c97cf05740724be5839634ea326c01d0c992f8e81891e897c307848a34bdf8efe45320c0c1e103012f76052918a8bc311ec2f044ad8b2e12b230ac0230c2901be3c6806e87fb109c1fe4bdb80863c225eccd3f1d952f5e0ee91cc97ab1e448c9437d83be45420ddc37d03752f4e216911096af037c5ab4b4183ba2d024aec5a112b92f4600e925e979f00840ff4bcd803e0eba5e5c5991e952f261ce922e8ac3152c2b04bc78f2a23425d8c29917612e363d383ac96a304b45c64b478dbe2d1a254c4a916a12f16012928297870dfc8ef4bc1892241125dfc1eb234d2ef60ee912e977700ac8644bb98b5a404a5dbc5a1090a25723d8c4810f612ed68e28249049e314a5d9ca25084e28b25d8c04d0c0a09aa5d7c4f507ed2eb6884827a821b3d1c0864bab8b7e17043c44ba983d2476a18cc6c706312e9612e85a704c52e8e02c805505b92e862b1886307fd2e7e0b1850c973b0cdc8dc4b9b8f061dfc3499062973333fc1ee8cde972f01141e84b958392070c0d54469802604ac2344b938b8e0f4a5c8c04103a925265c8894908462c3a5c8c42d083e25125c7cb8f085a10ac4a54b8f929210bc59a4b8d844e0cc25c4c1e7013607525c3c483091236ca5c1cb871706333c1ee8cd4970f2e0c665421d8b7208725c2c9171496109c5294b83970633dc1ed8cdc97070f7c1ec8ce296bb412c11b812321012d5e0e68b4d8d160c3a5a5c559013e07525a3c48f23752d0628c909a96570e447f64b258c76162a591c06309fa0fda4aec02512b92a7e02c8280953b1de43bf8758953715548c040cf8f46033a53bc1e9075129ce0f290fd00f601d44f5cf1f029d27760ee818492bf07740c348a18f2a46da3d8c0210f61225633c82fe90db155c4ee48698a2e266a40ac1a100b20ad489447f18d0e1ada3f7c0211ede07fa3eac43b17e11f4e2d5825504211ede3ca90ce8f5b003410943c189da1eb41e047b590ee3f8c45647858b06084239dc5ab24d91cde2ab8555190919f609a84e68c530684894461588fe0eba303ca37083e28d22f0c17d0e821ec22ead1ff03fd16ee2dc85b70aae15645b5907516b916ce3038287247512d602c827e8957092c5b1449b88ee12d2228c31d0615046e08d8b54889b068c2a98555094214fa08dc11b089a068c2a985550a7e128408d444d823600045c084a1089a1ebc22881a522ed11463c0877b0aa615543ad853c889b1dec0e3845083a3163c91b411b8f021dec08d81d10f6a1d7a0e8c11b000207443d7844d0bc21e1c3c081d30ef6073415b81a1202642dc7a282df072e16042c190f3067e408c35f801521b111365bb878703a61dec2a98555171a2e3c39e874317222e242d586c3056248d416e8b850cce) (ReplayFast.packedGroup 6 0x16f408e4f599eb2475a814c42f0842247a74fc0df1fc53a5605e91cd01892fbe1038a49053e0a1c509823d17dd0b5e3bc81f1075601d40c882d69c1f12d46444dc18e1a383a5f7cc8917de31c216bc1f10ef23f5404e82d723a5290601081fc89e3152c2788bd6836b29044d3413f918a1f8c09dc13f036a04ea0c2c1b903090b5e3bf87870ef21e0c31282d69af7269c52089a705de0bcc48b49a7934e28726a7c43f22fd290652a82ed1279269e4f782f1121124860ff81fb050e35ea47ec48912b923ee47d82ef11f923ee47d82f1134d24563f4891513f624841738a409a6b0f4c05282d892ab497402386431725244648382f11d2d23d625984e691b313a4273848b0991234e1468dc0840f081c52488d30b0215fc3bc87831d3e0eb47ea81c303de23d45d288d90b4e34741698a5f04fe0d7c008902891b32e943bc878304ca16ac38788d91a6a244474b82212469244617882e5120e08844934907959e23b419d892c91b316042bf878305a6236452f48f591ea169c7aa48f59eaa1de47ea87e90c8642642bf85ad0b5611043c187791faa0eb40f7870f11ea426474a820b0016453247ac90711ea0bb450e48f59222255419e88f491b30d7c46c827e9a6b34d46a7828b1c6934d6152828d1a693a7e1038779075a3f548274e97959e2abc19d898c9d2b3a7c74b86511d2949b665b824518bd37361218c3a9a3b34746e65211a4ea16bc8fbc49d076927b602b89eca25f016c04350419ee60cca7edc15f02d20e5a693c2e505de1764506490785e20bbc48447e98fd20bc417282ef120d2d1e2738b4706a1296e70182a51a4d081e52488d30b02081c8978fdb073e484452d4fdb9fb6234c5248207225e37b412c85a50b021e1c3bc8643013a43f47658fbd073e43cc19f8f9f03aa315454f805908760e1c1c285670116002c00780270266132c2609041163a185c590518ba07a002c8fb4fdba25e081c52488d31fb6462a930c6452327027c7d94fdb84be16042bf8fdb0c8a0e7c19f919314b5497e0b68378a41f00ac888518b91a62924103912f241e0e7c52d858124be3dbc54f8059070a484c2d7870523162cea92fd20f145d49760238234a46f30ec1228c52a41f081c524912f11a616041cf8a5b241e484625a8f6ea41f081c89788d314920e7c52d92110b023b2c54f8387241d484e015808aa41f0bbc62a8617146544be103912f149135ae6b586511ad944be907893d241e44bc9094f678d8e3d9c1be521197de3dba907c2f105ca24a4897d12f241d37366e6828b1a5d41de0509076a41f48bc626923723b7252c2118ada9a3b0a941468d1c9b8b380c1468dc49fb7097c1698f6f98aa0a3461e4f4b8efe1de47ed44118d8e01ba103cf6f11a629242c0857f040e0e7c2088fdf2422296c3228029216e02e412a8f4b05b110462089237087d43f60e590fd05b143166738d0d07b63362495c16d02c60e5a3f4c7e912220b8449547e985c60bb45054411873e169c2d6857f0fd2104412a92372189451e02284c507a943162c0857f228e1912208c5a70b5a160c2bf87870f06082c005800f17060f4c1ea84c50822190c0ea82351fc6134c19983509fc70d8418747e9869a1344105800b07aa2e0a103cf6f11a6169c2d585ad1492160c2c0877f0f0e1de48ed8255040e483c7f1839f21e60cfc1a68a5b0172431491884b5222207541bc8af302220dec3bf877924b20e5c3ac8513159e275455f87950fd1496603a923b9e4a139a7f1c8d3149216b42d38f6f23b60954907839f1fc5483e9078443246f190c91ac93d24270b8c547520f8afe0e7c49e82e3151e451e5c18fd1a28e3f428edc5a70b5a15fc1059007001640bc8a6d1db12220b848a6892aa3b70b8c1768a0b229b190c22183d317053f46321878707ae3f44008914c9edf234c52491db040e095419a85810afe1de4907839f21e60cfc9178a5b242648447b752139fc610741729235159e2a044ba9213151948d67f192318c8610ea917c2f11261451e3218787098a2e4c00880a5228d489e49688ed12762b3c909c6c703c21e5c2ec8a7ca42310d47ef520f91a629241a691daa3ff367c5c38db8a3ef10ec04580c4a3d3027432181e723bf10ec06151db85de0b94178820b0016401c2d385ad0afe0e7c52d89070c860f4c21f8b82a39b07cc21d46cb8d964762823c6c7022e411a8e4cf4d03a946ee3ca91a783c215928c9c2390016010c8888b4aa317177c62951818c863e725aec77f0f0e1de45ae9139046d45d60d0808893db0644041491593da0ba417989149b87009c6e15151822e443a7f1c5810afe3f8a8a6c045228f44247c182d8a273002c888512f8c8610fa707c7050b5d27b648282eb13d928f670786551479383e70786571c05449624e910ca22f101c02383d2a223015c0c8808a9c03132c1e74a3d8ca2380248cca3d05d624624fbc4e709d2123494549f593ee27d2428c8510ac93f7e0f985810afe3f647ef50fd86ca018488450d986ca0a024fbc3bf13ed43263ca8a7c91d723ac1798962a18b1e1c186830b06c2036c0ea4f6f9ede1912860c1a5021142960ee8a7ca0ef016416c5075a11a1592833c3bf097541661d6904f83d20222826c787034241167a38104a05f07c452dca5b202b073c05e4fe39f7a3f7e061809f0c893f6e29b87589fab07c41d64a438e3e)) (q (ReplayFast.packedGroup 6 0x14c9618a129b9f3c4414684b51b9d27de4c08acb253610744fb91d50ef23f5419f8acf01c22a8a4fbc9f700a6292431c896505c225d24fbd29b149227dc029841d0c721de47ea8343066a284c1708a8d256a045c5404861877e1b344304e3b891614424fbc9f7159d2d1e2738e3b09d127de029863914924a6c8ab87791faa07c433087350c6e160c2bf84e706a2284c09885df1fc627dc5a39007182a0a946854fe38f0e1e0c92e83d30666004c0208fe2a58717ac33452c18bd219a295fc4b5257b09fc02e80bca577045c95a52b9849608f463752b7a22202f295ac791221d27de1a189f6968f16bc6e08b470d714ace38a92b1843220b23f7c0c90fdd4abe88b825ea55b12342644f139e26294a409c1dd10253c4e20f8a4a9c77116c9454d1d84fa2f567898d1c8ed30b0c71d406f83c201bc34c876917a92f2e5e58748a5374a6c49852ab9eca1b9a94fc6c723f14a7631b843ca5372924171929980a618e4542529580da270a948c43d0cd14a363ca8564a50b108c53052838fb60df293ec015002602aa930c335074d495e846855ea47304c419948eb8a22122c2a342ed91d60bb4170892691d724241718a0091d323ac17782f111d148be2108f38947310ac79c49b1a0ee4422480c9011361255e51c82ed12ad48664ea80eb15c547a64d980eb149941ae8358562a3b70b941788926937b0d0c3874901937a0bb44804fc39f86426a8ebcc1b050e307a8dac9c501d62a9a8c9c0e1155d462e50e918185c22a3a7f1cfe303a93ce62ec8f38a09b1de43c1834d0e1d02c621580b0a05f045c3c980e12372195c815c7e3118a3d121f5c42b07d540a61cd86cd231e475a7efc6c515513f463e580b290c321841ff4f938ece419a7abc1e716953a5608c8bef1c1f3e4c09e43eb83c20faa5f7c11917dd348e67b824b1899332e08b8318994b0bf418c4c8b8f2a222a5f7c3bf0d8a12ea5e5c8b5117d222e0f0888a904b1e5c2b247dd83b21f7409c4807a0561a8a32cc1bd07fd081e2ec8e0e816317641f54053840e014c143829f03ee02c45f7882503e2201c3bc83ab17960b0411d858d0afe169412c865898ff43f40ea4bcb83ee413c12e48ab804a0eba412c20700a60a74143829f0b02322425a8c16901f3d1c0994807a09e097a32ccfd10cb11ee6013904c8cb331c466b8ce5004a201a2d9c6c706761baa1f5c79711561592029c05314a90bd62d185a519b1014e6918659083a02c43dc8d2317de0d34058902f0cb216042bf86450806101c05883fb1a4610740568bef0476081c2c685b3096a168c2d28259194a014c6318ccb199a203c63d4053804a07f43fc88010ffa2134424882511360bd463f860317960fac5368053191531fe63382c318fd1ee6321809d0f723a5271cd1b509d1348e0588c658ef23f52538cc7d115a336a32cc0b117de081c3bc80c51fbe29c432c8fd494e31084215919314e1246663e8c651232336a652cc71191233bc672880f8586047440788ac92330b0c45647b98b02081c5f780b10cb22fac05d80b90b6609642d285a3047616343c382c10c863b2c83b8a9f123248c471c8f5718c6333466c8ccb0c0604742de88050f721fcc3fc867903fa329400c835f1a453d5e01281fd0ff21ff4402889b0ace40a408e8c7318ce3d5c636502999ce336c6708f578e7a2f2a66ec48318d924662c085b304b23b2c54f826720ee190c1608659017602e42d2823b0b1a1e1c48c8cd7004a07f43fc8805023a38e467246598b66096411d85810afe49847ef85a50b1a0b04321907723d2462c66e8ccf18d20094948811c8b6708ec0fb85810afe097c32c82c10c8a12d41fd9193222e2fac2d98651190e33b4302805324ae16340fd45b38b1a32246728d0b19de16dc1ed8cd70b5200ac1da8d0f091a340433b85b28cb307dc12f823b0b0216342bf8659222e2fac7ab84b5205232246728d0b19de0f6c66b85a91e76453668787b5186d3d5e2c08beb042a16341698f57205319446438ced115a3cf43fc81fd004a008466a8f3b18693d5e2c08beb0b1a246467788ad1e7a48e232cd14d19f102c6103865903ee3d540584807823a201c0ff4bd182620cc217bc2f703f902c61038bef0cb202c452a42f78ffa209417b40b19eae02c2491cfef0d7102c68c0843f0b1a08ec49185a5178a07f4400884917a202c27f0c4a121812f4632a85a50b461de48798fe119f640447bb8475090630bc67a907b21823c62058c9230b4a08ec2c68bc503fa1fe440280b1230208ec2c0857f0c8a110c1608ff1213207d412c8fd119ca047463840b1982e33e4058891c924708ec0fb85810b1a15fc12f89230caa19445e887f91e7a213460a90290c8a0fec94b8cf70ca2100c676502985820b4c5d88c869247248c32b8d0a9247248c6854e0f8f262342491c1f704ca0d3470785d9124538fe01281fe9c7b392471e83db1c7d2f465e88c149917322c63d86992021383e321843f19f119665f782070b021964814829f050e383c321843f0c86476c67c50298cb2295248ccc8905a631c232cc659053e292232cd22f0ef2189c04481e9075a471c19a833f159e1e4c814841d087e190c48c85d90cb140a63bc80891e3207a40d381911fde16043bf8571230240a47dd8ee10a1e0b228e6d2190ff945363288cf6a09f0b4c6444f2983c6159479480b2823b) (q (ReplayFast.packedGroup 6 0x2abc4ea8af715c623e63c692d091ef0a7c14e8d1a85af35bc14f8dba816318e431e8a4900a61de496e8a3901623c6c16b8f9f11ee400c54f8f6f053e28f216bc64105ad02c63bc8a391faa014c31c92dd01624a641a88f651602484447c4b018bb2014c31c92dd021234645628aff81d6272247cc5d90ef207c41d583871faa0cd43c98aff11f2081a57fd1eb0c861dfc3c18aff17de40c4580845d88d2117494d4d199492014c6db829f054a35ac8018d189ecb4a643bc8a391faa0cd4029863925ba190c5248627259a3d949819305260f185c56853058bb21e4c79c84cb245d4c0e2108ac2a45f2a945f78aa89ecb17643c986b9245e2ac44eb8ae5022e3d140ec80eb1ec948be2ec86171dde1a64553922f15a54b460ec80eb0d324aaa966d2990ef228e47ea83350162190c5248627155a2b649668af4a5331de451c8a4905de413e5928a12947b0a1c8274a3994920bc432187790c4e28e40f48fef075a0cd451e912125a128e605892991472426419a8ff106f6292417886430c4e4c0c1c3892d126623fc497811708423ce40aa82a524221f740758934a60702c494c8a3921320cd452482f10c86189c968c92d126624fc966c4210c2e3ce294cca490c7244840da525781d6285a51cca4905e224ea4d2c53308c2465434940b1a5a202c247cc21511ef4b347cf48e98c72495a058c0b10c72292447489a505e223da474c639016226343ca86430c72156c78180b100a618f43208a490ef2189c3c182f111d244842ec88ef0d8e139c94c8335147229f430b81dd11f1495e3219256a39f473c26440b181622b3a652c117194902c605892d19f7a156c31c9230a37f00a47a940b18c8618e40588a3d2242156c7819192947b18e46bd40b18c8618e42ad84431e06078402992dd14920bc405891210ab6241c91340b19492014c31380b1053e083451e506d9f7614427afc2d31ebd418669091be92bf0b4c1bc456383ba158c441888110623f0418d81b912bd269e84681b9134d2dee29a92d0934f03ac83649578676418247cc8f91fde239a480d28d0d8a2dea0dac9a705de06d247dc8fb1201244e4ab82ef05e2244a5a8c78316a23df40988b93254a1322980c6a90b154bfe3868668a22f171c88b4863883e0efc4318564a5af16fc2fa49dd8a4603ac0ef842d0abe4b5c44081b913b9218e43190f6a5fb025c20f886088cb119434952fb8d764be62c385890c894bde373859102a54ace3c68bee82a71b1c08b839d0f1a076441787bb111a352418c815325654bd621c85f70cd14aae08b86c725554bce197832d025a08d25f4c30506e62fa41ba52c9839e030a8b9c13108ba0ccc92e928aa0c30784946906122e5111e22392c8a2e71e548b952f183820eaa977c23904b94bb609384dea5d707cc04f92ea9e7f1e1c05e807b032201d479f52eb886a030a974d02b02714b9e0138104a5cb182c25a52e3a0c21ba20c2c1d92136220c44087df1f82061409c48cda3f21c641bf88cd0e894b862df85f2a5bf47840ea52dd8b7e17c2592c33f1fa918fe31f8b249d2b077c74a52db8f1a1a6437352d9866a426296bc52301d6157c96ad08b026d4b4e0fa91c6a5a311845cf5211a3d63d2a5f7d21117dd12e646084b90d2a46da967c4610d254b36801825ea597009c08352c98d2a1a4a960d00301894a96348858aa53343cc1d681c325321324274845d0b154a6e1848692a2430cfc89082211ebd4a661e9800b0446084c12e5173911645cc7a244b98d9a047c3bf878310e620c425c508d83c203ac846905ea4af10ec7de52118d8a21c493d51cf88ba13a2701c423012621825aec5d90bbe27ea3b3cb5d21fa4a92376d1e912d512e625c9183088e0bf434942d785ae3e7a374c6ed0ece1ba26e2ce031b8943ae0b181aaa0834a7433449b581560752029c9b500a618e45248fe305c22a127f1d1f5142537063ca90a4936b26d44c049f780ba09fa4dad29b00a626d421c92c100a64a6c4da843923da07c48ab86370c72160c2bf89f70a6e19a427285eb211e41024fbc053253627dc94c89b5087219a42f59210936b014c4da92c1136a014c94d915703e218dc31c85830afe370433485eb211e41042734a29883e2c524dad2990ef24a6c7ea805313ee18dc20e89b51fc647541a186b1099a28a453482e1145928a60f0877f0ef248443ac85130abe220c4398a4905c2289451090eb14513f8e56580530c7218dc94d9157136a37047f783870efe1de435987590a2615fc2c187791faa0dec0f88fe3159e2acc4e48aa30f2a473a7f1c4e709160cfc0988fe3251537064fb8ad0936b4a6c0298661083a4a641ce87791faa0cd48ab837b03e218e42c0877f25923fbc1c3827d09d247541a186ad0eb2144c4da82e11b82401c05e808f1436152c0f0855f10fe288408b87bb142205544d549b5a3d2294c0f092570abe06e408b888113ba26d2964d29b253227dc27491d52423295c1708a1ea08307c43bc8fd50f060e1c1a881311fc641042644e03853e380a5cec117173937065ea8dc1005648424eecfc113b9391604b8861823e21826e7c69913092f2e5e5829f1b9d27de0298a490c7227dc2f58a8505c2284a701ce45050e380a5e5c78d17961bb24fbd29b00a627dc963c4390cd14b1634c8a16a56b132c56349f793ee4ad494c516da2da47c295aca4905c2) (ReplayFast.packedGroup 6 0x1d2602992c125d6191438ec5c904bd1c6e1828b01147118660d38bd489734704273431997aa097c8d68238860b2b3c18c8fef0609117600a8106860b06140a98319060a014c52480b122ae0e1c0dc8439258204244e48ac501d6475a224c6370f0e1e0c8318f2508d24b7a1aec49f09162e6a18cc35d063206140a991ed0a7227221aec3190c6629240c280b100a607c40a98439234211241ae89d6889347b421c9157034e4b045ea435d8ef23f548ab91ed24ea144c319843906f60cd4524805325820d7433485d317950d7634c89cc863318cc31a818501622924029877900de07cc21c91ed2342144c18c92f50a5a132c33485d31faa455c592833504b60dec5ea806720c62b440ec86370f1a0d640ab81870fd62a8c25c8ac686b32b5c5f78ae6863305c40c28153087218cc029915723da07c405891a10c6a18dc524877f0a8a0e5c49592c106f22f54952906c860b14dc8f642ed9e2e47c2167c01107a506160588a49030724c41718a8482eb18dc4938a9115022a1c4e088f91512132c74a8a8a82a729243bc86271f860e74170806f0e6a3fbc10c8637059e3f547f6833506f60e1c0a989d315b2286c55e81d90aa2025c592826902aa2ab408b8bc90f7620ec3ed835d02721d94075817482a701bc1678fed070e1de47ea8335043218dc7f78a491f860b84029879514262c940a989c513a2272a0a9c6270c6e0bb4134879503c2152c39a839d0efe1e0c0c18155060a0c64363818506b22b5c8318533232a054a1acc11703c2152c1ce80970f761f6c8dc43198c6e1dfc3138783154a218c8318aa90d561172182caa7060a2b4a176c795156a274455042cf94923f0c171893b043218dc0378fef0e6a29247e182e30162189c2a581e10f2a0b3c176838711fe241c0c1831885db3fbc52482e311fe1de41d38335059e1e540f0854b0c6e1cd452482e30c4e060c1768319926624bc496826902aa0c1608b817485db1de41d581c10c6e18cc1ce877f06ee410c499892d04fe01947d08097022e14442238938859f18dc7f78a4905c6014c3bc86270f060bb46b583ad074e070c1bd832f066224cc47f892f05fa085404b826902aa0b3c40d835885db18cc3bf838717d2418a10cc06f14923f0c58080b100a634e45798fed070e1de47ea83351fde1cd4170839d0efe189c3c1854b03c21e544ea8a1d157e060c592826902aa2b8c55786c7022e05d456d863f0d5606144d28aee830b152c5218b4082eb1b1c1ce8097179220744628891059e3d14373871b0e3a08642c8880682a71aac967406f830a3f0c03782ed22ae0dec3bc8fd5066a18dc1ce8a4900a61dfc313830502a63c6c56c8af5157a2ab42a8878d20c609a438c86c71126223c41c88c106ba4b6c0ac8ae116f62bb20a9c39715ea0d4c1bd83350c6e189c3c689d315b22ab40ec8551012e418c36381170ce20c6495586e7118a22f445f8bc902a622d40ba86190e910c668318671022e18dc56c80970aa20764313869702a61122182c77914920b845928a1a85db2924171893a830b01bc5808af280df06143ca8fc3160202c43bc8acd0c6618dc31a82ed1faa455c19a837b060a0e5c18c806f15622b744e8c1170823107c887406f8c6a18dc31981e1073a014c3bf862700de10443ca854b0b162dec389909b10fe274455d929f155527463ca854b0e2e22343638aa28e27145c56444118f2a152c5538ab715a61b1c20f91f922b50c660588b011f86061456686330c6e18d41768a4905c21de4827430581622c0456686330c6e18d4176915706f61de47ea833514920b84029877f0c4e3c6c18289d706a61e540f0854b073a01bc4e689cb138a025c36381170b1619c418c909b110621fc41888c1111a1eec6a48ccb1e8a1b9c38a80cd0432164441643198a26145c4e8816d08c21432182c7791e362c944d542ed94920b8c029877f0ef2189c1828319066a0bb419f893f0f2a07842a582e3073a23fc497892d12661c6436381170822025c2c58891126a06fc5bd815912710c661d683a703d20e5a182c2e30ef23c6c47f418582e21e545248fc305c20e7458080b100a61dfc3bc908d03e23f541d58335072e060c0c286330c6e0c14831831915ca2b745588097022e111c578816d08c214447dd8f4907ea1eb45ea44478a32055c47143198f2a05c41cb837b03c2149484d8883110220c47e0831902a22f5c0338d3a86331dfc95f837905fa332c55143058c6a0cd43ca81e10efe1e0c19f8a1f142e1494831909b060a220c8b98873118228644508447239506160b8877903e20eac1cb835306f63f5419a879503c2152c1ce862715ee28742928b2521360614557888310fe03a436381171062230444686e71a920c6438987150d2e4ac2846c17114920b8c58080b100a61de491a91d1066a241c1d382ed072e423483151d18c6e1e540f0854b14920b8c0298627127e0bb4499852520c6025c84d8671110621fc460883723a224bc846892d0d8e4bdc7a2508d8ef21e0c19f8305075a070c197505f86762a027e1c0b115093d9684783329b7747e443f4db78a4a3f0c5eb4d6b867e0bb269cd2351491346e1768a4883071e540c14d19851a34e2580c0b114920a861728a848373182c13e418383c2148c4d380eb20be4234150888103723f040c14a3d8c2e266a058c981159e02c431c8acc9473))))) (q (q (q (ReplayFast.packedGroup 6 0x182c14149a5969610ea430c15702aa2aea3eec5a325b91ee62d292dc8ecb079c03f80bc8e3b005418744b98b8e0f3a224c1c3202904b604d812d009108662bf89a4825711240378779097207cc0958a430162030c5a5809b139a3fa459290ed03130c6412f412b897207cc224821900de1e1c20e8435139a04ac0c4871d04be0994305821505760ae405c80dd21e2010c11381d502a20dec03f8067066a189c5958acf0f72132c3b289810f261764103922e8f731ee44c087dd040e27123eec8610fba283608b8aa290c3081c8da47b9947226320c4c4b900de081450684b900de0814101812b089210d44e6841d03e608643138783017a023c0e7809b23c2038c06c8189066a095419987b9159e1d944c087930bb248bc563886115851ee62b384cb159e10d497c86bb153a07cc05e81cf0f060ccc69d81ab0efe0264499850f139a260451c88bf06b32b8456441898f060624472826282572a1c22484b9086a4be42b381f3043201bc095871d0b02182c15d82b900fa01dc05c90970f722b5c27284b116561ada095ca87097207cc10c806f0f060d6427284c9039e04ac09790f101790d6625c806f040608141db8449086a273497c856703e608643bf87790c4e132c56d82b71a762ea47ea8b251656143419a8acf083a1d944c08793117e17641ac8ae19392147c5684adb8efe1e1c3bc875f201a12c456d807f0172411256dc77f1a7602f415e8f0b0132182c27989d0950f112425c8435139a07cc2e387490c8a4abc05e8581141b404c7f844b9843201bc3c184e709d212e403b8a0d0c76027c5438adb14861054264845b07ed2b6e3bc8fe9097202ec5438a0d00de01dc03e807f043213a4273838315ae130422f845b02de2d2a56bc78315573c942644a87941a027c2038fb2941b283403784b900fa086427484e708921e0c4e6843b04be290c54384c908be47847d94a87808e2e4a506c06f09721de410290131fd128263bf87790d561d6a25cc44900de12e415d860b0e3a027c0d944b980de031410c84e70892081421d80c50f06027c20380bd0386473c31f444980de282431b86331f7601dc03e8635043208ec3bc8fe903e23f545928b2b07060adc15a8335097219a47d985eb04b2072c3a4806f050a02b432382fb148628348f686690ba6208479e84491233139431b806f050a189c1ae82fd13022b3c48c8add0f1a2b542a786c50dd622f441791f919962be248ccac7077e2462506ca0d09cd12e631a84390cc2097c9578319008612e2183c58b060e43c2521c1c3259128363c191cf20c5282603780c50cc210e410c8a09036512e627484e70f0612e2504c4e909ce18d431b8783039e1d2425cd1cf097213242469063040a16ba38ec645139a1c72501c77f0ef214cc3af49d1857a0dd414147658eca2a3a4e6c77f0f0e1de45d592dd134b160432249398a3e2cb218cc77f0f0e1de418c49338c120fd2486cec71dda0f6c76748bf8bb2341245ac6872019224e3bf87791c3e127c3af488f8f0e0b8602b805503a906168e9808880df01bc0c282e100a607bc3bc83ad041a0eac0a288630e362922431c78705a60b5463f48399fde02223f5c787037227dc7c142e185c2061468d4767921e107c486436181be0d84184474980820f4a32cc00f0611158e36283bf0cb212ea170c77900de0b840f681850f0e1d24320809d0ac602f23a4c06f03da061452480530ece3f3441c87490b0a1faa41cc18500a618d497a476783da292402980bd0132083441c45638ece3f52170c053030a158c323806f041a0b8402981850c8e4b8452482ef05ca01bc3bc86271a4e2834504842b1faa0d0419a8a031e720a3414f8d3f25ca372a3b3c3ab06821d9a41ccbd51037182c13f45638ac601bc1708a49030a462a3a4c1ed14921d2431d87eba57e1c6a3a4c6450c161c6e7b78287053e32222b1c053030a18d42fb806f041a455c31986350c7218dc0f68053257e158c1e786350c6e07b41e9800b0022026c95b84488ac7292402985628c3301840ea45638ac6425c5ea45639ede0a1c14f8e3c8633412c11c43058d8e158a170c09d246241f210cc77921e506262df85c904c506163bc90f300dd054e0c5808a80df01bc4c040b1838245aa037c30514923f0c1708b01143a02c47f7806e8163054c058806f060a3f0c58081850ef207cc29b8571086a132c20e87790c4e2c943b240b18162054e1828219159d02c6058806f0ef206140f983ab070e06e47ea8335164a014c1828b0114921dfc0a984350ace4bec3ac415386f607cc90c92c10ae22f542898067155e045c0c489d480df0c145248fc305c22c0450e8305030a02c43bc81f107562c940a98f1b03721864037818501622924029877f0f0e1de418c853925ba1c6c5ea825f017206448258efd04711c6e10990030e35186630c806f80de2b3a30cc0b10ef2054c78d81b9030a07c41d5805314920c640c28a4900a613942b3861917aa084c38dd1371a763c9a30cc0b91e7d0c6696086190ae1054e5678779030a07c41d583971faa0cd45928053060a02c4524877f02a61c6c96e87490b0a1624305831904aa1faa403c0c304be026c11c47498ef22c940f883ab00a61dfc3c38749086a19142c385c90fd609fc1b28011002a01740ea84cb02651fae12f82132006003c69d83c48ecb2c445938e4515f5) (ReplayFast.packedGroup 6 0xffc1de80cd138a0cec02840cd8ef2189c3c1833f074e0eb41c181c3138e0cbc8fc8f730d8a4a2c4e7405183c24a3444188c1106221fc3ca854b138a246436381171116332c7a28353111a1b9c3dd85b90cf2033438b87150d2e01440ad87f283030784946887f10be20dc3ca877900de24b431b8647050a1dfc313878310c20cd419d83a7075a0e0c0e081c3164e0e740488be907fa0ffc1f283bd15ae06041974ad7a2622a82430c1e1251a21fc42f88370f2a1de4037892d0c8e0a143bf86270f062b5c04983fd07fe0f941de80e115460cfc1d383ad070607040e18b27065e0e740c0c2fd1ee62f0c9458511157221840c04ad7910620c43bc86370c8e0a143bf9131156a0e0c1d383ab067e07045528ca506e92a1e7b9928a843f00ec10f492d80de1de45d4892c94fb1284274492f863a0992496c12b00de0a143bc8783125a0cfc1d383ad21320e0c1c881d703860cbc17e892f14fa270417589d494fb2b3c53e8af715e62afc898897894fb0bac5488abb14fa2a0a497c8ff159e24bc49f893b14fb2f0c41e89798f1a3eaa496c12b00de25e41c18391125a25de4bb8acc925b23b4496893d159e241c47f8793127e249c497882f117a17647a2482f905e20dc6a482c322450bb6176912292f33fc43bc926112862aec4a18a7d12862b3c2168a8723250d7629890d485f71de40378ba906ba0bec095806f173625e47f891ab031125e6095835d0c6e0bec948456584ca0c8c12f435d80de1de45d4806f02560bec1ae856517362aec84c8ff1067e062615b81888acb01bc095835d12763fc415b9099067e0bec56c435d95ae18dc1ae85650d97109c56145658ef201bc17d86cb0ef22b5c19a835d03c643cc31b8acf0f2a019c2b288850f9625e25f4d131156924664e2929f138d0d7656b82fb06ba204e20e866886bb1de403782fb0d961de40378ba915ae2b3c2ad82fb02561dfc40982b7056619a41d5835d03ae07041bb80670ef22ea447f892f127e0dfc48c4813867e1de48798acf05f604ac476881312592d460f1928c964f27048998a8292f3078c0598b27012602444bc4ad78ef243cc17d806f0ef22b5c3654b278f2a15948d78885037a3f4256bc943066a0cfc56b8a7c95b32e6c0c44ad78ef201bc5d48acf05f61dfc21681e3251a220c418887f0a962a1c5478aaf13aa0e7404881171026332c3dd82b705660bf40aa8373157d2a1e175902f1501250e095893090271e54885888a86bb18cc5f5877f0ef20adc10182051c3e1d7c042906300ae0d723f0c787150e420411c46cb874e19f615b826486bb282434285110a7d0bee3bc90f305f6426433e835d131519f656787950fc2191c4a1806f0ef20bec1d3839107060dec8798ba9050a0d744ac897f0d96263a1aec06f0ef20bec1d382b7175216fc09588130fc20bec84c835d0cf91f864a182fb21321f8455dca8d05d62bca3f0c9430ef20bec1d681d700de0e9c1c8838306f62ea40338acf0f2a1f8457b8abf15ae27523f0c2eb0862270454187e1152129f64ba82eb1319250e17d9099025624ec09580670ef201bc5d482fb074e0e441d681d7159e0e0c1bd89198f2a23fc4978ad7127d24063ca890091df498c97348cd8a5e1d62409cb9b25dd1f86292910486bb16fc2f586330c6e2d4217dc12b00de08ec3bc833504b2096c40985eb0cc218dc19f834b17520bec477917f1fe241ec1c1839106ba132c56787e112fa2a948da8423185d1f8628985d300ce1b1c31b86270fc2263c4ac898312fe1e346e7855111991f8631b81df02ea0df404887e10fc61f2c46280b31e8a108c3c68adc86bb1394931830906b923be3bc806f175218dc2e98067159e23bc4be8991155923be36389a113a6262c5468ad903b60df4048842322f50bee3bc806f17520cd44778ff107222b3c4a1806f11de3fc41c88383056a18cc31b866122fe3eec323828505f6208479e85bf0ba60f3c48c48ef80de23bc273492187223fca477c647050a0bec41187fb0c6e19843bc8ba90b7e498c5cd909312924b9c1e98cf911de313415a859b124126860f18795085a29f2479c795083e4292477c7790f060ae41d580590382070c55d8fa10991204e03787791752204a024c3cd0091204e3ee83350ba601bc40988f3067e0d2c4bd8acf12ee23bc4c6497785d62a12479c77921e60cd4095806f0c4e0cfc7f8897b07062b3c4798943899623b449688ff126a23e449f48f3959e24f43c98943117a24b449b893f125e1b1c2a791f890271f7419a85d300ce04ac0378977067e0d2c4bd8acf102623cc59388ee90272644216881293231e542168bd3037a3ca24bbc33502560cfc1a58977127525ee3bf87791f6125de49e842b244d23be57b8aaf06fa1e3481548138f2a204c0f18565110623047a2899105d625da409c79511ce204c47749438dd63d14362894291e725ec4d082eb11e52f2e15c83ab00b2070455d4bc9875a070c1984bc78cae2f1a5cdc00b24512d0625884e8965b14948b64b278f262ab44e986c7022e17640ec8f68960307cc04f843501812bee0308a3895f327fc3af485190a20f82578d197167d280e3bf87790eb6280c35d4ae195c21442573cae70cae194467c4ae799ee19546854415813e1052570c50f08c6151a56dc09b00912b5e0aa8db695771dfc15a837514712a1e02183189473)) (q (ReplayFast.packedGroup 6 0x4fe84d87a71f3610cc86a909921da174c19a8a6119ce0efc53285670e1a132c2698d0914da298c4b786e9090a04fa876d03d0b861d240238f5ca1ab4264142829f18ae430e12d810ea14b171411b48f183b2076c478509f85b60b7401f82590b8a41b41a18236a1371e9c83f909b0b46328a84dc7a720fe3fc484c86390aa6328c3818681211b1adc35d874d0f122eac26585f7067e1b82840c70d21791a0634186810f1141b612c9064a0af1e9c2b38f9aa09f3fc41c88fd1011140be2d586bca05b1c9c1bc502b81f6040c70d50158f423e6a7e8c7a508723e6a7e1c81f0eda1baa367c6d10d9e162a7d8c1f320591bee34e86fb252d3eae2198fa58c6e1e943364f998f463f527c1d09909cd04f60ef813c9edf1e643ac4f6d879e12e47b4c5cb0f113d165d585f09e7f3ca42fc4f398f522ea2775c42f037522be0a590989153025416f8643097121ce23b84831dd520be07e80f71c3607540af911c903f1e4c417465f8aa20e74318881f0599158e31587930bb2197c45488af10e6158a432c125029d03b67b680ec8ac721942b14f2984ba17142f84d279a4e3b22793c5870e9136366c68e651d0a12246c34f17890a398a78acca321863272785c31d01c93c163158e029dfb39f4733847f1b113bce7328e7b08fe361a778c02f076914ee29d87609d9f1dfc3ba86668ccb1e4c21586649d8f17a42f187209d37219440e40f58bca17ac39040ef8f4219b2001c0f5000603ba749c2591bd935f65c681c51eb91a863cb81dd0d412d262df924e968b4a8c0d4854682ff05ec0bf8d7c93d32d145a4851f13d12f6e06d8bda83770b940dd429197aa0a42671c60b19c52ad63ce8ab499970cec6654e918c6243da52fc60b14bd11a636b846896f71ca45bd4bd18dbe2f42708c5cf24b92fae3048bea92ab17244aa4dbf880e2e4a6dcc1f30ae127c60f092d4852336fc4f88f150522352a59ac5bf0b4a17d220fcb351e0a107c5884b359e0a2cd2693ceeb08fe36e2365cd270d96415a303ce110c0d36367488d8d090635fa748c487090a39aa5cccb9919e538f633080c49c5f11241984e2d813a02f26c8c5c90465157e3cb855e98ff364463f49a5818a34ec22489a499c717246714e29990e091c62c4e27982a091c5ff4e259a16091c63849f19b7e0a4c78a40e193e227e44b180e113f938465168425144909066858c55048231c2322c5c7080e1912706c483075d302e60583db1829373e24184771a0500ee01d909e9b972ffc1208c149b5b38146b484811c19365678f90689b234ae491b4d8f8b3a38426b5cd8f1b2a11f46c84cb7992e1ed46104c3b8b3e3a2a126c24d18a630ec1238c42849b32dc126823f18dd32de6b58cb69b3b172411a4d6b8482317a6adcd5b091211fc74d4d5b9d2612047484ca78cee19e46534d3f9a7e30a4618847d187134fe69f848908fe340a69fccd90902334263fcc9f18fe30fa69ccc9f049a30fa24dcc9d1926325c24d8c9a9a4f415c24084891cc53296007927e98ff090462d4bef91462fa633b86a29743328461f829318e90f666498c9907b23252594ce77052638a2593c1dd22052bee94584e695c3326464f83df19252b6652180b101862d2c3a44ad7993e32541ed8c92958313a426f81270991105631d8fb708292ad629b8570954b177c2ee8b3a94b731ec64383df19012826169881a9407008461440718c0a0a64026914500e1272e2cc8df49287296c14f8d5b053a296a48cc9431231271e6f08e2d05263a1a4e0cbd51491261e71382931bad250e7788e2f051e378a496ce250532396a14ac2951de638ba48cce251cb60a4c6ea477390321dca47cc51916312296976814e914313a495684e6911b03ac0ec833b2555222e3c3886181ba11b241ec2690ee5199641285d90cc920be2ec865e8fe736b423e8d9c8f63167c0bd87b08f77132427343178d8e0c5a373c0c724ed1b2e7d28d848cbb1e5c452455f8cba157a34bc1c3039e02fa22fc4e908be139a1fec3bf16510f965de883d22450bee0b38ae08303127490a41758f2a3e64450415b8c12100c1f840518ef243cc028412b8f0e182c1418afb00ba0752057c5330eb101460378779175224b4028806f05f60e4415e80af1fe21dfc49086370c6a18cc7a4812b02b614fc504858a82570e447f886350c661dfc1c580af1c3e04ac2c5415b80de0bec3bf80af1c3e0af45018afb0d0a1442095c7790efe1d7c504868722d214fa028c051130103362608132815f081415f405180a224b403791ab1fe221f41c18335128602bc56780cd0c6e189c3c689cb138a15441be89190fb503364eb80af825624b431b806f00a2250c56780cd10fa3fc41c1837b23560cd431b8175073a02440ad83e51546154408b88f9015e06021f2c5510f1a077c31380eb0302055438c9047236a3a542658aa883032adc74a84cb1571056e55a8aa5105e4a0a066c87d066a3fc41c191ab03be2a4456e8ac115620e74048855122290146565892d0c6e01bc02880cd131e056c213899282b718dc3238959177a220c41885250f22078c3bc82850efe189c3c189832262024c5d0897f077a0e0c1d383ab066a0cfc0e081c312fa0dd417e8fa1230613244c340cd825623b2028c92d0c6e250c5678ad10d9601bc496863703020784946887f10be1e542a586271382272c1ce809107fa) (q (ReplayFast.packedGroup 6 0x24ac1b48ff8a62f0e3c15f5315886e19a2989c7771fa921462ef8850a62328fc4f982e914d542be29281dd215d4c3e1618a00a61b183c1b38282a617140425853098a4228ca4dac2e113694b7696e83aaa60b285c1798934a6031ddc1d65219a432263297bc7750d2549268c3893325ed3c862c092489c1f37c41d087888d9b1b3408c8e0f1e414bee0e2877905b94bde7a482daa5eb1a9c356858aa5df0e3c813426b8dbe0d4210ec27f04f6183c1ba4005851a0b0c302821d000a09aa976c1a125cd4b861c8912ca5bf0bec2a152dd838a0b7a96dc09f01320fd295fc4b308a949be5d1808a9a9718e40284cdf857e016415c48e1856612d22ffc7770bfd09b61aa926f04d9229e04e82de8af315e41da465b914e196a14ac37b1a66238414a48cb86f6232c14d8cde9197232c6f182a71a9548e636f92389c633a2c6a682991c6143fe0f788649aa33a8487f8d50892b125495f43b187ee4b341d852d58c1a13ec1fb52d18802413a967c5e90d9d4b3602590bf07e54b262c385830be14b1611b903b007e0b72944c4eb009548ce9448401076e002c006923307a54b062d28960a57f1a1427a8470a5730d2c8f2418782aa0dfc0c343cd8c6e0f3420c43a98f460ea2543ca871ef94ade1618bb0a5630e441d5513f8aae44fa5ebc5870b0617da41dc39122751fb6891815507ca20ec20e87ed0182019c5eb52af8d160c42956c4750212363246bc1e911ad4aae0f381aca54b0224601529f87063fc294dc7a7074d4a663938ff2a5230e4487b528d8f4e3f52941d0071f3d1af62bf85870d7943fe14c8e36a0131e8c804461984f6017430c48c985e6085c048862d119243fc05b423f847e323a6b5c4f708d519ee2cd867a9ab7356c6b5527f8b0a162418792f2a4f34b1450f5277959e0cf4509516da2da2b1217fc6cb1589034606882fe901f203c0ea4eef8b32164c2ce8eee9b1f164c6c7467b803a0aac33d45f38b0a16042f952618b0a16042f8525d8f4a18e43c452378daa0cba85ec5a5217948c68318666a45f006c0bc8072820b00540068104a1971c048654e458c623912914c7a70bf1489e302862282ff05fc689817d1a8148464ed8b210a4a2c6a900c04d0f5535de23e8bcd1aee2fa22eac59f0baa2fa28f8c0c9090247ae33b8456a3af10f409f843ea3a31e9c33351cf9c2202a482750ad8a4a077485651cb82c607ac29881aca3930e1c82151c183860eb28dcc6b1260146d63208788a343170c1e7518382d6460a46bc38f22751d1646b8744a33707c41d251978b4617c28bec41322fa2022804c34314ed07e60fc8021018e40228cac16d0e620dd21d4c34f03de0ea28c9c5a30d69462e0c78106a307059c00b517d8396103c2884f6786763d9a8bdc1cb0a2119ee33d8f88a1eb05b487a516da2da337459f51738e5214428b6c69915a11ca6394872d0b1545ae31b8808a2d3027c20c445d801a11728b0c5c10dae162a8adc79b0cd54516015805b0109020e0148082a22b004c083510f81ae042a885c40f0e9144164018f88a0a3125c8285103899a42d217fc67f05fd43de3cf83a6a1db180c1f64031806216b410944bb904a458425d50d58daa1e22025c0650095413e023904ea13f17a42f1858aa1371b4c387508d8f4a18dc2b881c50831415e00792789dff3bfc11c413f8f4e04fc83f504f8b9e0f4a7edcc53188e0f6c6244df186ce466a4cbc6391eba0ff61fe82da932b16142c085f6918b167c90042f582aa45f4891413fa0ae426438688c5027e3fc431c81f50aa61e9c8bf91ed08660bd42c085eb132a0e4c5d48f1b132e0a040508fdb1bdf47247ae49979fe20e4c2bf9099066a0b6c16e80a5046e0d044cb8ad09ad3004405082371eb926568bf8433213247b438688c5027e0cd44ca899709b22b1466ec699159d265e4cb8acf158e1a642658ac4932b0bd42d3909919ba3d344ca8d69209e2b426b4c2bb19cf0a44524499599ba23147f881f50aa60b440ea8061132933764628ff10c72154c7ae82db014226564ca8ad093370ad404442f5a2fe10cc87690990e1a18e42a987a720da3d740e782f50b0e17dc879849b22fe10cc8f69099066a2b1c4cbcacf13022b0c74a89308d131a34344878889371b5c3c4868d09910bd62a98ff1118a45fc31c9099213e1c348368f5d03960bd42198f49027e0b043d3899b0f122eac28785f7067e1b8426584bf0766126c3238cdd22ee0684562899719ce37c423c8dee99cf120c23e8e04932f2f147aa899699bb34fc562499b8aa63fc4462917f0c72426484f870d20da3d740508995039e072c17a84331e9204fc160864706ce183c1408733050a0ad4285858b1ee617948ee835109b2052c1d98ef5158a36344cb899b1ac6121c6f8499b890612246b449978b3e0bdc11e8cdd18c526561c383911c46233c14048c59fe2426431c85530f4e1a043f187030b4642323f1c7a720fd04fe3d3813f20fd0ff60508280827f04fc68742f58562430a09fc13f05ea336484983b3076e3064004848d1a0504fe3d38f9b086643b42e9909b1fe2426431c90d5027e0e445d490570e1a440c87b8ce718ae34241fe899312b6266c1df8527132e132c4ca43fd9a122edc19a8c39027645dc3f184cb118a1ba41fe8b12a1ef1364269814b21ed440e15885a7213d43de6738d091872121458483bf162d) (ReplayFast.packedGroup 6 0xcd434a924b162518ae2a985551fde4082277c797084a13ba2a4c1750a261e042aa80ff1fe6147628e85210a2a2cca28ecb210a2e2c62277c1750ef6071c1d683350aaa3fbc3a380e708b2052c1ab4459823241d21abc869133106de0ba80e70ef6154c2aa89d90a3a21b44f089b713c623e40db895b09b627941ab82ef21e626b21abc56313c506de2a989e10f2e21b408c8b8b20e905d628987810ef6071c0e6855508b206ac4ec8b0f170223e41ab89e30c561e5c3ac855513be1b24587851d0a921a5435789e50d8a2e2c43a8175236e13bc0db8dd297171dec0e390c686af144c0e681c708b206ac5c0855513b223e41ab85530ab205ec21d8b8a9703154c5654b0f8aa6155428cd265096f14644f383958a2e277a1abc513039a071c22c81ab13b2154c2aa855906ae11645c0855314d20e545d3435791f20d5a22cc513096e11643ea45198a32149459947d58aa61554389c71315a111663c0877b08b21d6225bcb2f0faa15542ac8fcb0f02144c5f68ff30aaa15647e58553137e40845878617162a109425b47d58faa13b42aa8ac88fab2fdc3ea87810a263fcc597c5530aaa267a3eac5530aaa15644df9021161e185c58a84250fa92c3e533851714dd23e621289e30a322cba28ec5550a3a2c3c29188f8961f277c28a89da93b3154c2aa8559161a2c3c28c89d8a4cb24e457a4b1b8016499228ec55313c2154c28e8b1aa6171e0c8f94f8f876a0ecc0058f8e8167077c05944fb89f64c2a9d4d0630cd54e9e3c88bd2a74b0ad40cd8f52a717169c9c5426d8cf2165c39f86050d4622cc79e882704d916b62d69136a5db035c97653a3819211fc22a49a38b3a120c39e89a320214e8624690b48fe3168c38187f0a73f3e8487a47138e262b2a49cc93913a54466165876b22314e763d38f60a7371c3463f40b583c602d29ccd23907ad2e460228b90a72f454c0d5539580ca184413f5393815222a29c8c0a7002d4e3e8d680bca71b01d403d8f1ea33314d40b191988103020403c8f24a717096c75e53898526166c422889b244e1cd479053878192115a9c2c4c326a14e0e392875a82a7015c0a953818cce4dce3c187790e1d40e62c588cf0be102ce049811920ce02ca40fc1df2072207a7b4c60f0b15171e2e38f68a6971e540f088509e23043c3334d5f9abe3c4275cc73d0ae5270616982bb13813ad67c385731d721cf475a4d5f853a0a7c6af53438cf22312416c0c70cf220b2336c77f0cd94cce386928c965b07745964db783ba36da4d0c6c713414cbe0f79342847f08f411f40af8e4a02ba5a4c5a31691218e43187eaa4bb00949a54d6b8f464cba346c68d1ad50f3605383cc9b1f16846c7521d8f4e3e6a87fc34121fd4706251921ca31f154c92e508d886642328b4c05926e541ae0ee906a965b1e445964415882a45a23f5c60b0fd5269e3ca89a6836b0a140da50298a9e40a243ac79510e91f862e487e0a08f4dac61f4b299652376a419c5990c3513c604f88088637463c6a442c783860cca0dfc79109e105663638117073a15340ac81bf208e20cc163831aa333079407f81aca2bb0d349a6465b8cb646626e5c77922b90cb66e58bfc86570cb4195877723810dc61b881c126660dca9bfc34f0d714df6062907d013643c29bdc1eb0a7206aa833c3bf10be21c41ff876d20cd3fce1c98ff2a42f12f404a5005804616748024e7386ea0dc430784b49aeb027c90b4a3d947a2632378c6f10dfa1e22657c1a300b64392653c5a10b263782397ce731cf2360c8058dda8cff1cac397909e8b7b329c657867f1a0500ee2de803a82ff05fc6ba53798a22142c3928546997b04c436f88d88d6332f41ed8cc68d531aa43588be2a6ef0d3c81f53758f4241fa97ec63125f94dce15a8df0a6e31374222536f8f4217bc387536da13613829b5c23f18b54da636a8330a6cf0e1453b4eb78bb23ada9b2c7270716387a938c55124e13d9e3c98f66a6c7131c3704ce199a633841ed8d049343177c19c89a0a0eb078483a53618c6e199a845c44517051a8631686a08ac3422c2b0535f8f3e3f529aec33d159d02ce3e280b29ecf17647b3535b8f4a10e4335507186fe41c2938c63124e14ac63cf92b0878b0f141cb5359887611149abc09f08354d5615f935385760e0c1415351839a1e225f7c5a11c7d215642a9296913b2fbc44e47d18b421f429a7c7a31fd1111e3c884469b6f1e446db534d8f460e9a9a5c5a103f90ea61c783a8843f16f410f53498efa1d6a9a3c28305791fb61bf87eca68b0ad47cf534386824cf4859c35f07493c1e1c28f0688531e4c04984290c560bcc2ed90b2a6830c9411b533f83d2471a99ec1ef06820494980832ea67705c42a1533987223fc299bc7950ab940fe0f48393207d4cd61c88760a29701b48a553338eea0eaa32ec62b0cb94bc60e290869c8f18e48eb88889c171e7c1c392f1208537260e481c303590a3e1478dc91c150a3e14782a91c8d104e31b8412a66302a47a14f079e0e3c62997c343074d4cb61a186d5065e070c7dc4ccb8afe161c2f1923092f3443477881aa906b07844bc883519954cae78e9186a65307948d45327a39e0b72992c1ef0f4e0d041d650eb83ca43aa293c52713c14c8e8c38b9305bd4c863c4850126350bb61bf82ec89ff13fc0b7531f83e23ee298ecff108894c6e3448470a633)))) (q (q (ReplayFast.packedGroup 6 0x1d0c4eb4bcf80361f5c3e08bf4976705bc0ea40db81b604ca5d5c58505052e9e9b483310b8217c25c8c2bb06ca0afa149cddf1c560a4c7414b7fa0c22dfa5c5c4cd09921ddc3be87830cd61d8a5c4c59f179d2e06072837706152dfe6908e5496f33e5475c4b778e7a17525bad1e3247d2dce06d81d496e3007434e4b6f8d8e2d325b6c0cf0bf12dae92192010f7d2ca66e28b2896d317d418645058a0a4d425b3c7290a1d22762cb873d113a3ae25b2c6030b2e19dc7c68f8690af1c940b747f78cde17da2bec67f053911662cb860309da19dc3fb857d10ae21ac22c4b638f4e19ba3b3cbb30ecd2d7e34591ac96b719a484980c496ab2b641ec4b4f886e3d82094c12901c92d3610b83391eb114d629a8be4817f478405f41c783ce02740e380bc9667071487d4b318f4217bc83f4b2f964a0cfc8cd825d174a1ddc8098e2e9633170c8a34b13824e079439b814e961f07b404e81d4961b0fbc396917b083505a613b8169224e0b72585cca30496343257ec35f1ee528ae14e80011b7d28a6021803f03a9277e0e58fc91e1a18ec20c4497892e0f1a4ecc677274526f600d817b1ee926d61b581d4936325549938e10933300540854993821a062c0ea47f38fe6264c6d884831b35264e23b84791b411fce3f98db4927318e40f8928d013a24e438491d09273433494691570c721e9c1b280610fce0a0483f86f71329246e19283230fce23e603081d491ab1b544de48cf8e320dfc85648c387ea0fcc306850c916f0b4c51c48ab869a4a6a43ad32d0d4617d47b448718f06172c27883d290db166c0fd400180022e422e3c0010b8d21a600090388de30004378486180024112420c001136920be00093209053000498d480f80024ca23f3c0011c1d1f6e000880e8fab00047a747af80024a9a30cc0010c311e2600092ae8f0f00048da47818002218224dc00109351dee0008b4c8ec700047a24737800220ba384c0011bdd0b8600082e08d130004344468180021a02377c0011ed91b360008efe8d47000486a410d80020432345c001171119be0008baa8073000401c45f580021a2a2ddc0011e81156600091a881bb000406e45578002233a2aac0012095154e00087628a83000438444ef80023f72255c0010ddd12a60008fac893300047a8444f800219ba226c0011e8d0a76000878883ab00040ea41d3866a2ed469c41c7800201ec03a8f1f00fe079404e81d52652454c11189b083030004344891a823700040c5904481e300045c883d28167193c7c240038b0e160c2fa40019716046c5ad800316ca02cc5ba8b4f003a00045b486cd093a2ddc414859516da2de47c482ab0cf61fe440087fd16de21343e0889b1ef100060008003169e074c2ac884b10063dec14e8b628003000c5a78b6501662dd45aa800102961c345b94003823602cc5ba85530aaa12a45ad8b690b4200940e38b5503a6000c24f848b16fe2dc406480f110021ffc3eb88a3030203ca078c0b316ea071c5aa800309162dc4064849f16fe19dc2548b6903a6046c5ad80250b422d945f78f7b089a1a8c45b87d701e204d425584ef16ed11360598b7502362d6c2a985550e6a150c0d3844d16cd000e0598b7509522da40e38b5503a6046c5ad85530aaa14fc0b881a716ce000c4008f7b089b0a6c5b140038aa6155c3eb928f0005074e0598b75091211fc5bf844f16e1071e059844d16e9060641f8be882371ebc0c0811b04b62ddc3c3877b195212620c0c18116d1046e08d900f16d1046e0e3811b03a642dc01491fb0ef61e043ad854101662dd424585bb01922dc22ddcb770b26046c011877b0f0200a48fd90b70eb6150423a83af10961f640598b750aa615542dd46158566401a2ddd33b01e5150605988d516e9074e0e3811b16ee074c5a78593004602cc5ba85530aaa16ec064847f0c2a212c3ec80f302e205e42a08b670e6a1d5c6bb8b7e8b772dc439b83db16d5074e5a780b316ea122c24f8475038e2ddc2ac884303a6230c2dd8b7f16e22de45af875d8cee07422acd01916f1074e0e38b7708ea02cc5ba849f03a6164c2dd8b7f16f22db433b90190c0642aa0e9c0b316ea122c5b841c78b4e0844014870d038e074c05e80b316ea1e1c3bd85590bf247bc33547478e1a41b20c0c0b303022dd2366c0b316ea12742a985570e1a137a30ac5930c291b2600a82808c57002c8bc4549834a49a228ec00b0469145e14c8f6a8783213443383c0872b24e429283948a2b17142fa44ef8aa6155c38684e688b343b400391ea88231a8c2bd8fe686af164c01183ae839b2fbc2d09101115505d67e28824816702cc3bd81c707562ea41c88b0e8167154c5658b2f02ea02cc19a81c7171902ce28e84ef02ea144c0e381cd0aaa15642a4874706ae078428a84110a2e2c545148459077e039c0d580670166253c94683430d9a2bf2208c5490aaa13bc1ab8747023215645868b330f22104222ccb1503c2046409c87db10e228a47c984588a9313bc28987810ef6071c0e683930eba06b42538c408a3b1f9c277c55509de2cbc28e93770aa6155c26f84ef89de2cba28acb31167d13be28981c7039a03fc0d683930fa906de5198517145505d60ba8171165d05d60db8553159605d407385130f021dec2ab85550ab21524315879709de2c2c58689930a2e14540f08b1516120e4c81f875d1082) (ReplayFast.packedGroup 6 0x40ac845c02b1fe540ae7a993a520551886168828922d2020c14281f1205618843d19079a35a243a310c2850512020c16881f120564a0c78e83511faa1e7c1cb836503aa18842bf9055a12e3fca815c38503222a7c0ea85850c41406e2a38543091643d27bcc19100f63de2800c35f18f13eb678e93229f430a141528cd7041e3d527a2c20b041a002c7a244e388e6138a7a8cca525cd3bfe8c391d68d9f18e43d086cf053928de4d683e51445243e2aa823685e3243c1788a369aa30c9414e4d49890a1fca589c7f309123ba2577c72b0b151b6e89f86db0b152bb629289c893d72ac419d898e92a716241404951a6da13a2481d2a1096212fc27340838fc6020a47bcacf131e352455846af8ade159c2658fac84f30d9c1cb4083850a2bb413c80830d5e4484855933f03d23fbc131806f04460b7447b8903166647aa481c28500de0b7405086c3205644747b689111aa123de142806f05ba02841448029034227ac4888cb9051a31da357c09d21a23bfc5f9444b98fa0a3466b408384f22bb41448285224242ac13182250446020c8e381c1038a0b7402993732062112c80d83968107194c84c8285217e0a2403782dd0396071405083ad01061ddc3ba879f072e0de47d091eb209e2ccc8518ac08ca73194868444b80de18f41cad2f526e509e61428aed04f24cfc1448385006223dc81a806f22423e7c8bd909904c6088c16891eb16263d4404a907884f345ec131917b21320a14576803122420a2411291a7237e112c34a86c30b56084c0068df104f243cc06781ef20a6053c452878b0f3e40048a3900d1f6a335c152828906f62b3c1ca912713aa433c577427985a60b4484c8289050a43ec48887a3053a1a0436786d320aa09e404a8f43072e110c3578a3d22022fea225c28515da44848bd91a7237e089484c80310896194c0f7814f228e422a329d09921f624443d1909b012a422a225c28515da44848bd91a7237e0b4c168909900620a240169137236e160481191b3002a035406c87770efa0a041c391eb213641ec04a850d08960a9466b444b85120dec60b8c1918261cf422582f10ca6240c4a990cf12a147ae48890faa34f0b4c14291a6a36f43cc0f78277236b1e7c1cb51b3805a408c4308015074637c414e51a9821207bc08651a79f3e00a4937517b85120a141a6806f15da095416f80a11be2229c1a58bdd230e0e840188c2b23ae2e0a8bcc5851a21449e1788617127d440688082f100da278a880cae7129511963948464a1f730141528cb8a1db00a464250e7891e1cea47bc8f72025435606e846ea18f1d5414e50ad8d121b82855c255069a01bc16d4c2b8b8e0f4a36ecc3518520f6c61546d98dba1b642c54aed95da099213bc27706ca3c7c0ea50799e86110a576caed1ea9250e2218f03128534863a6829c95db097c1128285069a01bc890828917462bb40c883851a421c6a82fc4bf098e07541b2839702de40d42998508a0971ae47b68d5e8dff28f408486fe9a430e7c16887e7153e07542c4936295db0a146908088872b274c57a893b15da076c3c6839502ad411605482d108863c0c6e2503fa0ae021c09982e0a073183414e4d6d912e02524f8c9f1234d3486144828504be0994112822104461c6c16991d51f3e0e8402c9169053a35b4909828922d20a746908ff2a043117c0724ff39fb60a7c66b4d6d83e202741c28fc7153e34462c486e08d771ae435d838711ef160454f46ff91ee34441528d6c8de71bcc37f829c89c712c42714fdd81ba1a4a7e4c01502653eb60ea84e50fb604cc7c9c0dd09613db67b68f8d926a0bc45714f6d99ba2bdc178893e9b7b0d940ea4bc7978e322a51eca3d05e24862603c6f90e160a7214dc8e10b023f32144cdbd05360a141449007180d36f614d82850512401c6de42899eda0a246034f6d851236f263ccf7d09cd0a26142829b200616047b684b5051231e27b6c2850536400c029802917463db40434f799e3e2c3a7b6c29b050a400c02988a704aa466a055c05d01553dae5e884e699af342c66b83db19c931f663d8c7d07b6321a3ddc45f0f7532fe6638cc107ba32fa7b4c6cf0e1d3d660a1814903a91ac63588cbe9ea320247a7d04f17050a8e873821285130a241518c8898f333241468c78980f33241528c069b7b0a8c6de4f47a6e647ca7a2c57f046d3d062e693409c77150c2a387291c753c3e9bc853e9dff014c8014e55846e454c717cf2303a9383e0e58def838a06b21efc77d0eea1c3a0cecc4d188e0f7c6294193833a064c0ea4dd3929a251c34c894e9b6b1e9c83c4db183ca225a6d0c02b010d366e0158c84988b1a042c5429b853631141518c54988b0a6c6224d7784721b340b091ac9a73097c5174d37898a0f4214dc29f05363322697d1d1088934b6916825e9a5744f40444d2189860252654c55504712f3e17080869503035c00b47458e7a1d0c72e415782ae1c5c3a24a3d926a23b407588fe93132624697858f1a5926262ca859b1ab925ce69b924292e31e64390875892db2b3c82f897492d325b44b489711c8a25ca350cde51e1e3a2a32dcbcf100100f674b8acf0cb600f41ca833b1561196e32d833b15022ab44e282e50d41196e4ba8a3d131e2624172862d0cb5310669591b31bbd2fde8c1850c97eb3e6494685f897db1ca42844be58eee1e0c335417d82fa)) (q (ReplayFast.packedGroup 6 0x1c6a81fc5c3011610ec800c05b08353f26521819c9f8f169c89b4f7993ee2f527b4c143033939265d2901304b938d62e286cc9b43020c2f58da09b8b0e8c6dec02702a5368680982889b37498425a4d5d81060a2469fc5a720252bbe14e84a989522bba68cd16900b2417c14e429f99f20a7c6264c1f9f96184c8b04ae78efa2b9a5fdcdbd0c312ed603a8fc6965f117c8f044e38c1e138a573c6130db12a6679281d494b71cc492f490392060a72469c79b0ccd0a1e4698e35050e379a469c29f11a523560cd903e833b0b840454083833a020c1428a5b11aa1e84333805315320d341064a99a0c64dcc343820d0426098c005932d0631296e0ce88d50f42199c38d8083050a4b947aa48d5833a0a1403791d08fd7133408447e980223f22336cf7d0129138e1b3827c889f1a24237444b829a052c0d5436988120752177c1f10fd50a8e3d09380851b41e411c428b8eea19b20cec083165e0a1414482a3033a07a404183850892186414582a5051a3002145c28505120a8c0ce81e901060e142248619033a305c1458c888547020c597808305de0a8c0ce8d3b03e211245a580c5067e2a62151c08305462cba172c27b04fa00342c08212854706740418289050a0b947ea879f072e0a8c177ca5b05de4602151cfd50eea07c405e8d3b050a0da413182a30d990b960ce81f11a7611245a5808305120a1422583870c320b9446a8bd485cb020c8ea82e5033a07c40418449050a0a2422583870c32138c2ec8acc889706740f88d3b08922d2c22588d51ea9112e04191d505ca06740628d3b03e211245a5843b050a0a241d0808306d200c41a58397017a026c2258d9b15ce0f4427187e90bb2132c90c444b850a020c0ce8369006234ec0f88449169644dc227857f01e2112a54cd09908750b9654c82e516752cbe8ed9234964b0d347b44ae79b420d9c61548d5833a0a14018820d0afe03c46cd42a3830a15fc2c382a306f11fa65fd828b183d138e2718d191ab9138e14582a51c910da60f880bd1a760a1412f8185052106760418289050a3de40ce87e9067e41e484c802916b227b4114808920ae29fc04381e90342016c5dc9013075a0b8487f85830eea04c428784e284531e8c46a419d9ef2020c144828503e206740148b591772401c8099111164a2cbc11485810eee1dd43cf8227096a0da41c28075034e068479183a311ca3dcc57384b11a7e2b8a1b4d11101160e5c1708bdb06f106760f88f7901060a24142819d070a01d403d8191034e09ec79183a3169645fc20f8dc4833b3de483c8083176a07c47bc9079050a3294041819d235a4c7c037828907420da4800419d833a030c01591e0976b2ed452d43699e8208d4191829d05c20e8c1b48857263141e619f82649ef33de40418289050a2ee484b858120ab12d438d4ff3898a0e8a4f4c4b713d13de61428f7900520a247f989ed190a022404381e905c2404c2bf844b098a40ae00083d49fe70a241428f790052444480381f10106404c2bf86cd04c60d2c7f983a30b0212d48a3844a9fe7404c2c18285200e4754014911103e2290c06182e123c2022c1c281a703420c2c8bf90209ef3020c7bc8ff31c22400663f8a5a9f4328a41184a5b94020b9450e419d9fe6020c142819d15b20a1c2c284b514b53de6041825f245a3fca7afc45f1b6d3d4e1b28b529b6f0e8c170816e9b43002c00891630425366e66b82a511f5302e0f381aa981316041db4b538aaa1b32227c02d226e160413f89f7002a113a489c74f218d06160e28184874702ec05c81d4830b27dc2c286cc81070614041828512260b6c16c806f038a3ee41d1871a9227061485f8083050a413c38d820f08951cde3be8363065d0e8e106820b0afe014c005823705b50bc601f8236830b0a241428185019e07bc03782f1265e0d0487f812521ba0eb439b91b485e30bc41428185019e01bc8e88083036a0a248b48059050a0614067806f010602747bc82df07461e7c83c43a381060a140c280cf00de027416f8f1d25060a2402c8f7903de0e5c8458276830b0a2414283a3122601bc8e881851f3e020c0da49138f464cb446a8fb91ebe0d7c0f4874d072d0e8e0c282f19f3e020c144828507463d5410789131e3a0bc48c390fd03d208342bf80f092273e8447dcc0b18110bc617887a31e3a461c1cb83670416002c615462189a2105e00083d087470a1403790aa85e30e1c105820d001a2d4a0c2c08305120dec142806722d2061480090b71ebe01bc8e890dd082e366c82a8ff3230e02a404a902b12361b7c0988bb5053a0bc41d1879f03aa244c0a881911b6e23ea20bc28922d206147af808320020a1403791d121ba016485b8417230e36843104417830a0a1414491691ebe01bc86e80592002020c85b82d1045e105c0158f53274a395220bc28505123d7c03782d11236474486e86211fe6105c04a835f1ef93d7e3d18fb906863d7c351491b873e246a815c1f512364262800c18500b2020c1448285013a07c498f806f05be437448d822f21323f543cf902b20020e5a815c07b1ca90616041902b030a0b54855d1d1036941562218ff30f5230aa310cb83033a30ac14f87a91e0633e20c2c621050a40ac02c8184a0570a24142862121fa45a4041809d03e24a0c7de82df0f061de40298a2b20a918861448083050a0b4478e8621216e) (q (ReplayFast.packedGroup 6 0x45a47c5403d81060404029803d16d901be0e78f4d05bd00f6144818300a6033c0418101050a01bc3d3866b132a07bc1d68279027e00f488d42798f5e421c135c06121b106d67fc8e390991014e0418101050a014c0878f5480a7020c0da870d04d606d414280830202126401e82890f460eb413c871b0dea45a4029829c84f307143d185e90bc618e48438f5d10ea4e9400590a484d706d4041870d04f106d604181010bf2060c0da803d217e391a0dac289053e0a1403781831746040401e87e7036a04fc13584e6853f0404142803d02da06d20c1c03d030509e61428101007a24540b6c7a720b1040608080cf010604043868083020217b42f382a102da00f41448285053e0a945ea86f521324cfc4a186430faa13bc13c42a582024cfc37b429f850a0a7c84c80310106040415085ed04ae471c0e28285054a1eb488442a58106040438082a104ae461c01e816d1e06110c2f691c7038a0b7c818877f0f060b6499f8285051244dc1af83870d260b5c230848b19f20a1415289bf096e356216bc03d0a8e28f46d38dab1b32120c7c6429f8512020c08085ed20250406080911302021ea404182a105120a1414f82d717aa01bc84c825905be02846f8866f0fce44840b6803d24c21d8c1408583070a1b8426586fe85af0a1404181012186426214fc1010f52020c1508289050a01bc84c825905b645a43378ba30fce448401e816d053e18a49308763153e160c2d18385070e1b842658a3d1eda0b5a14fc2570052357213bc35f0616162454f4101807a0a84041810104b2461c12d816d08863c0c14f4101922243cc3cf81ef120e34fc5ea82a104ba0b4404185c502da00f4144828524c2250c2f885a51ada09dc8258101006535b6168903505023d0c0308d6c9223241c69f816d007a418415091211221357664282da9a7f241c01e825d05120a1469f8385011134fe142806f054205b401e808324c2411454f82dc920f0a1403782a102da00f404182890b4e095c89b82df1666448472491ea90cb414c4328e3485430a840b6c16d010600f490e890704b23bfa483c08302da35f412b8f5505c61bda0b6d1f502d90b8e0f48b8c82db05b47aa808304ae0a1486185ef2132139c5e8816d21f600f448382e312d905b66d08285051205b437b4d1d82960972539ce3504b91bde1428089007b29cc7cf8a73007a020c144828503e23e6405e90c30dee02645ea881b0fcd00f60418d1d007a17e268ecd1d007a0a1449c4d1d9a3a1e840418a73007a0a2414280c50cc22fd4788854109c62f5268ec28500de29cc01e80831a3a198c4ca81f11e224af45ea4d1d850a01bc4444a73810600f453980cf0bf200f41428939050a29cc067803d010612644ca9054955f2c9c4d54a73955e29cc1428083007a0a24386806f17460274037835105be434419287e6955f29cc041870d155d346602c92e50fcd2abe01e8aaf0bf2020a3b4cd7316261da2656d06523b92abe53980830e1a2abc539803d051232b403a819100f60e8c7918350995b2abc01e808317ae10e414284e7017202ec5398289235a435c1a8813124723a7c0ea4aaf94e60a1404188890e1a01ba539c083007a2fd2029c05325ad12662d38fcc82a7478483e403d81060a148ea803d02a63e7c24c91f521d249847e38f78893329cc0a98499010529ce041828523aa054c7cf803d03e20a245c68a73070a3f1c041828524c23472539c1f1171a47540a98f9f007a020c14292611f8e2f5413f89f7001a21820a9c03d01060a241428027034234fc539834b04ba32b4557814302a60e8a656c34b013a46dc3294aaf83e241f405891e11c6a035c99e4a73851200f40d082851ea100f601e91d5010629cc656909924c22aba656ca73007a307e0f889a4955f020c1428f9f03e2096c95e829094e700f4041928d0933096c7aa403d850a475403781f10476020c144803d026a47d41a5911321fe2ccc0a7905326be29cc83e812709be11d424c82570b8a38d42f886530b1a0e5c1af8acd260e30dc62a9209018e32b224ccba504ba17c4014903e807b020c24c91d5007a0a140378259114e0a861508acc8b4316742d089cb1c2527ae2d1874d0ec51ade2d186810d6d126614291d500de0a2424c81a723da01ec0c880751112139c4c1cf250745126614291d500de4d6c04191d5007a0a14037849904b2229c905825b0e3523ce567898312b223cc4c54499810600f40f88d75050a4754037828909ce13a4143c5eb0bca0cfc1d081f1111202e46528b691a322bbc52d877d183d00f614291d500de07c40418289171a3f543ba803d0ca6229c1128287070a2a7c182c58109310a1e041803d22420a148ea806f114e3ef4849841d051207c45c68223044a0854329809d1faa1dd43c5909926be019c2e9837b072e0d940ea8ca50266126426084e90b4612c42898acf050e27ac4c58959060a25f24f5c8d1155a2ac455791bb0c2e470a143cacf1d2e260404185d305120dec46889eb155a271430b90af0ed60faa01ec289050a357401e816d870a05b201ecd5d050a00f40b6d20b0e3500f614480831aba09742e28fd50eea1e2c84c935f03e22e3414291d500de417c20e849924c2139c2c184b5050e00f40988f7d1d3e0e8a01ec0830ba60a241bd8e3502da00f282fc2891faa1ddc0f880830162290c71a832f06be) (ReplayFast.packedGroup 6 0x34dc5958278850f3b1c3818e1e84f3455c1438f9103da34dc1bd8d7504f2019c03f807700fa0ad485b8f1f219a40ec17d841d074605442ad890d0dfe187c55746ff896e1bfc291490d8a8e150c37fc4cf2306468456d42fb850e34dc13c82b5219a40ec7c58f91216e07b46ba89951f7601fc2ad937d17be4b7c17d84b70c3e284a13ccf9103da0a1c7c58bd7132a174c2ad83351a6e03148748e2d083a02649a9900d11ae1bfc2678acf158e1b1413c46ff8ab6151c291916d1a11187e6ae8c9c850f0a1c3c3828722ae34dc15a90cd1f0a4742143c28710562432287cfa11ef10a1e69b8f911a7643a404c86ff0136235c0f68d75099e0f447168fa1050e02b4486915708ea156c32382b11d9e474449988eb0a1e12dc30f91fb00322b5c47d8cd718fa490c3df87c31e7a212c95b90111c3924367c881ed1aea1bfc2678e2d1a763e842ad8c7f12591bfe7c881ed1aea3e2c2ad8d3709be1bfc41583b3076a44347c782bb0b063b3c8f3800f1a763d1c5608f4921de11c237fc90d0f0e1bfa3b4cee916263afc3f946ff921a1bfc3b491568a47156c29147699a6e0ad48668d9123a11bfe3348f91028a24341d181510ab634dc03f8547017210748f38f8b09be07b48398c7f0dfe3f1c25e915700ce052c1bd82b5164e26bc4d4937f0ed13f1e56d8ac101ba43c2486d1e71d9e19a42ad8f8b09be3e440f68d7521d234ec04c8f470a8e1ae43d391d1145624cc87784b722da24327c8c3511f171c347c54f8d9a6e0aec0d9809926193e2e69b87a11fd207c47a392ff0ab60a1c32380ad0cce3b3c8f3907f0c6636447c5878710560ac469d81b314564b6c475850f096e1c147c6861f88ea2b5c66b88fb18fa243430285970c3e226444f8f3d10924adc80c8e1c9f1b45dc66b86dd11f631f4486801b0c0a490c3e08597113e187a475c8eb0a853e2e3d0907f0cce3e166c88f7998fe284a7b6cd37089204ac15d4f5581ba20a2291d2110a42148c4f34f4da61a0aea5a2cb4520b91da63b486ca9e8f235c69b4f4381ea0a7257cc79b15f1332e2f7879b23ce332c7a3855725e93c06871903c8db71b6c14e4e979d8e150272ac7a119952be657c8e1e9c8f0dfc5964e31847e310a709cc4d047a31a26eac68501c9317e31c8d90847f4dac11f824918bd368676387d49b330d8c1854d73945208d26b6c07500f6005a6aecc6d047a31426a0c29d1a7f0d8c3bd4d37850e292227bc4f70a7934ce10b8a449a331a049064ce58e4a0a7265ec77f0ebd30ee92a8f849813139c36f88a08d2f053c9c6869697ab15541194ba1a47238449454b6d8b8e40aa4c1c29d105e1a2427d8982947b460c2854a159e46005c0ea80df0665197e04b865e937f363450b46ff935a148c51341d383a6471235ac6810d690a6e2878511091611ba143c287053619a2086c0270219147665e84e687bb0834105857f0a390a9667c8ce507ba342a14dc2a50f420a6c14386fe930f3c9479186f68e3700f438d49838c1a1cca4a1c60f04f924562c586d90bea4bca177c60f05390a6e062828785364c7c14d87a1050e0a141779007122a41fc3338939a5ca1c8248ad3330535244681e913901e10bbe143828505de0834105857f001608dc83991650c510bbe148891105dd16a62d483b685df0a6c3d082850512112483f82ef0ccd2446143829b0f42332c1428289122a2442496ca19141e280450d92fd142924566f88d6909c5244633087d4920f000469b81d49197302413f47ad91f631f414c8cd68c5f08341058581001a0fd21e2c2330c5e08c2167c4e30b8e0b3c1b280f085370a1c14283c5200e0a6a3c3d0b722ad0a6e31482a5078a0a1c14287871f9e00a405d80b900b20a6c2bf85810502022c83f907302c23c0472a4787854a0a1c1428449127247441779156854b0a941e24295852a00f44968d32878b1c843c391e7078a0a1c14289390f4e455c68c8fd48f0f0f143908287132a0a1449c84b48e371c6c7344721807a2e8237bc5c10dc10f161438291078a182c4ca91d0878b0a441438285127207c495e42cf84fa09ec2c282ce850f0a1c8ab4289807a232c6ea8d410556396a143d1d523ea1c843348287050a0a2437b8721087200a488883a30f0e3b3c94690130b060cfc92c83c48f0f1bdc1438029050a1c8488891e7105602ec01e879b0cce1dfc5158ad68e431bdc1438029050a17ac1094287850e19a4143825f0dee10e41328289219a0a142738721235a1e9c8e8833f0efe32a2390c075032201ec4c14287850e1bdc3d386ff850a290c0588b5f16b62f7c01e8b4f18560f62143d28d0bca17ac37b8289050a10dc21c86612126198c27384e90e421adc14381a703421bfa143c287072d1c86274847509ce0a147f78721227e162c309805b1f96022c0578019007a328438d901118ea4e2461f471b807a261a37fc191096213041d143c5994a0f1237bc2890c511a4e2c9858f1cd118a601e8f9085af47845f942a5850a430c94642a1807a38c214fc0231ac10a2614490730c724a3412c91d085130a14946833f05124b9425a8d19241622242c2858906ca4d8c1d1428983e20a1414491d10892218a144d28d066a1e9c0f8828509c6174c71e80c508924d6c14e841d0c321b041c28279959e27246e08aca8307166c61d41018db20cba041d1611581014e2e085c50f0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b41f54fcd93de4d744b54fcb813a27da06fc0df06ed29de3d38a769f8f2dcc1874fc596b629527c9c4a1231519762508db8833f067c1ea4425884a19725a1c7970f1e2d0a0cfcff90b8d06560cf819503a93e46892917e9f1b460c2884f8b8e9a19ba7c2c7290a193db60cd819103a92b9e3c18ae69ecb15fc8414339959e0ce45678a0f067625924e1c08525de021a3f9c777074d0ba64e182e913c51da65b98016860f1da43f98487060d3d7e54482e915c50cf64c7895907ca25fa19cc33d067106c60d889b29eab0e4415f4f478f86212c1d7416782ce142a79bcd7f08ee3612736c5051ea92dce06f8b72877f2b1c56183bf1cd92a965528a2f0bb228c2783cb5b14393ba630483f697670e7c1c18bb2995b0a441af8288970f47fc5c38cac99cb1e7c6724ec3a72a0e0c91f4e9fa5f21a02304c609207138f6517842b145925ce30289729c3b284c54282e915992c462c2935492974c1457144279f8a252c2138b10951f4c0c5664a01807a4c4249ec7a31751249e4938a1d12120bac5004927924e0b9c1798a8e924f24f417489269c2f1e8c5b1c6d516c525f675f830e8de7183c30586f286730ce44be4b87a3fe2e1c2428eec9bab492428e4d99a32a382c78385429aeb4cac8d14d71a5aa0a721fcc3f91fa90c461b592510621357e28184b09abb42fc81a933097db0a74453930c818f031c91f451d8096465491f43f98eee2282063d19507f101362b3851c807719e4063804d0c0a00ea230c46117d935266a482471df935266b88e1508fe385a69bd03105bd32b676484871d8922ee6f28d1f117637425e4d277130122b64568f3724412d8e1a18bc88afb1e842be46a19abe1a82149c03d052502ce2c780b2938f00f44e34b5ba60e292213bc2b504ed061616881848ac7122480244218842158a28bc01f0a2d246601e8918855f00f415742f9807a0be221bc02d086d2d3e3478d98961b0acc876463b83ba3f5a0b4c63b161902860508168802b13d4249858107ee00542c184708e3b0d7c2c182b10b021c74140471f8b9a0a720acc71f02b12cb61ce927090a31e544284af98f26470a17bc03d05ed0bd61bf82f4935f123c90d48f3807a29223f8cad115662b2c59689c88f0f375c73482ab1a85180601e8d611b160aac68944398f4e427213cc9af145904b63438dd481c734dc595812d087219a409680e30e1a4262071c12d1fa210e40f9935b0b7e2d6c479812d0872038c9ad8fd103e6290c2df8be5211e0ccc13c40e3825a07cc21c935b16b616fc7e888f3025a47b469b935b1c7a01fc0f98439018618cc96d8bdf0162026c87880e30a22151426c87a5169e2f942df8fd1211e09e452181f31e02038c26485d306620cd4567898115a22b0c9598ac684f309e484c412d8f0e2be4992812d22ad0346939860101a104b669b87f1056a433403f812d1aba2be41c18cad16c619a2656c1f11a6e0e0c57c87f1056a433403b807d00fe04b46ae8f23142a15fc5b1812d1aba2be45f28f6496c702ec2738131247238445a68b6296d73c8c1974b63968e36da3f8c4491a761fc40968af923ce3b3c1998b630f4e07c47cf8555145223925b1c7f11a6e0afc0f88f9f23a20e0c7b64aaf80362daa3f8caf9264a2be46ae812d089228542d387f0942b32b42fb47f1818a2be469b82bb025a35747cf8e3d0cc60afc27386df24720a7486b801126191e1e98f8af88f0b0aec75f8282825b2be498f8af9264a04b221bc7851f5d0c1e23d8d491d8504b60968437273904b6946812d15f234dc70e807700fa3c8c6ae83070f0e0e8a183cd370f4e3fa41c18f73025a2cac3f881f11c3a01fc03e83e715f201dc5ef80c311122d8c04d91e10c6624cc18392df0b4a2d023c3cbd71d3e455a096ce1d15f20c741908d3700ee01f433480b9017628540968f230746037c0a8841d1d9e01fc0338d5d0f4e3fa43c391d10dde0dec1c18c7f17d635d40b785090a262abc50d4e1d9c3a4a3275fc2bb06be0afa70ecd5d15f234dc190831d20e61e9c7f48383018a3874330829d0ef6003c8538f8c9c3b34dc57c87a703e23fa41c18f730cce18d469d80f115f535d625e80e3025a43c26aecaf9067e4a325a6c4e708be4a2a589d0931056099257cc27925190e2e1c58282946f1b1c5be49af946e28ca34ec69d22863e1a4d4d26d191d09e669b8b2b04f207cc21c89a916b64b1c38685e515b24d6c6a583d8935309e421c8fd10cd2174c386835109a62b3c5098a8515462b1c56886c70f1a2d32486c30908d20c2a13cc27915951b063b093830a7d13fe07a8af884f334dc5958278896f28e4008831884f309e48ab42fb8dee0a7213cc2790ab634dc25b807f00ee01f415a82b7219a0bec3d391f503e20e0c5a784e909ce1b042f282592126243405c866110c21adc27f89a907462b6c37f49a98ab648ea486d0930bca07c444488f380a22d5237fd183002e150c7c944ffa07a12f407884c3002612c427f93508d83139c69b807d00ee01fc334931523ce097c05d904f1e4a132471c8f5e896f09e41a582790dfe031421b8d3704b60aec7a486631c7a34ec12c90730bde174c2ad833509ce0e3c7c6829d21de1b0425b855b159e2df447946ff84f20bec1a582790ab6139c3d381f11f3e474406284371a7634dc05e87e104be080c10291e108d248c217dc34d04f3) (ReplayFast.packedGroup 6 0x6560ca8546970b065c5e7485784661554393823304623e842aa80110026215a5b1c0e320812bbe693906f1b5e11f46cf47898c1e0db43648788944349e45674a0fa6ce067a4c1ca2d2612289a293c1cb16d9148e2918527167125b60068203132a0fda485c40901e123e67c590ca843f385410f8e5e91d712d448c40e18872038246ac00103aa03c4051801690db003c187485380ba23e2417c5731f2a21b23b3c00f1aa51cce4fb8bfa8d4b0b84894446981ae1dea0b7c46901e20f4c008816e8cb30f3c1e88585250d15f6241873d1205158e07a8f96872b12fc41740e1a1320382198c49f21150936071816da082199a070c0e10f4209341988ba925360e0c1c8816d04c600f41ca85630af90e560b689a904c60384198929b0722385c0718394866305b412680e10f420eb40e28f5d0661158e121824f18dd0cc613180e31a3509360708e5502da1e848f3870f0cce18cc8dc83310ac60a14131864725360e0c5d48109191e15f412690831c4a0ac45ac902f1c52389c34286051a9205ca2bec64705e9158e0b6826301c21e848f3870f22ce074c0718667066218dc1d681e911d627ba25cc40503a9126e3a686f0872b28844b3890b145a28cc08b93a6866318cc31a8394862b0224043801111a90bde1b68732858726b4036890a82db03843d08b6302d906d63d0857d0ef505b607085ef036a1e841d681c51eba07a40eb929b0e0217a42f186e30c8e1bd40b6803d062a0b0c330857d09de0bd650f8a11143641544d542c381c6191c3358f6120c623cc4bd87670ce20e0c75d8ccf19f633e463482c3189a0ac49878c80858700f401282f7118a287c50889ab13460b0c24482f4862b08fc1068ebd214e0e0c32c833082db03842f781b50f420eb40f4929b0e0217a424d86610faa2d3c0b68c5b191a0c54507416d847e3af40b6449b8bde1e843358f6107b22e4c25c843d001618ac26686cb214e08fc50b41b581c21e841d681e925361c042f485e30bde191c37a8c8f036a19843ea857d09de1ca41cb8a13007a38c465c90b71d7a429c1588c05001e126c23a88291ab506d601e80e10f4217a42f780e30c8e3d840da85630ece32d22b1c03d1c6232cc65c90b71d7a0ac42cc904b180a1a9461d8c7686630cc4841416d82da420a22fce5d1cb61cf472b412f8c123eda024c12f009110f625e84b88663090c60e8c5d0ac631ca0b6cca3191a158c610416b807a2e12070c0e102d6098c5c681c30672479c198416ba53605ac07083831af209741588e4904062e945c681c50386075c1c88f6b0bca3d743d38ba90ba60a14071896d09d2139c5c586610d6e31ec21e816d053a1ca42a1898110a6132422f841a90a710741de84bd07c212c442980e70fca283409b416d89d211d4273864722c217f4600816d02e62bba22fc45f1e56260a63dc4e908ea191c6508c751926406c6014b8b8f4e038c4448f6100a2252464c416b81c205ac1318d788d230154800416b82d637545c681c304ba2e943d380e109d2139c5e882130016003c34888f3171530065ff82c318012e2e62d8c8d062a2962577cc63058631ea0b6cc71058632220b5cf6b007a05b46ea8b8d0386070412e8ba5253644dc1718d7d0f4e179407184e909ce084c005800f0d222e2c31b816b05ca18a20b5c7a715de0e1c3be86b702d60de25c5c43d07a60f62348c30d16d21a4431b866117262e2a481d0cd202105ae76184e302d6240a6eac0e11af3139c5e88338970b362c6bc82991a2505b6071816c928701946ea449b9966406c63b4049814e0122177c2ef153d06d60718f6111e62e1472940e181c60384334929d23a103863d383ad03d2070c0e0929b21b21984070828507221adc4a184e909ce11d40da825d174a179415880e3087a191c71b8401093632e42c590471c6538de3238e3b1c6632e20dac4e707060e441d681c3132a06d47188a129c673014659901902e62114302889b1c663ae471b41b58b4e17dc36d91610b8606d24a1d29b01c2038c03382b71c9238c44b28a1b1212264456740e1a1b210743d383ad03d2038c27484e708ea2f4404490dd01c229b4534896f12ae2962070c7a7075a07147ae80e1196632e46028e31003e250c8b28c76a1bb00f464750d98f4e038c7b0894919692d962dc8b6482e7007c0b9501b803e26d6302817280bf017c1fb49438c8e0a643028173196523ae512890b145a26b48a58a3282d723ac2a1901b02d609ea475d01b128623aa06dc0db1369433e07d818b0002005a473c1e303ba239a866cf811065431e35586b30b15281e05a915f0122281a855c2e1010942762cd925b040111ae344846aa1171a048c950839926090c63142498492313283cc029214d41ce00583d496f3166c5bc81fc913b11e444e5061a39a07f253dc5dd14f5417e601800919351cce3078732a0bb15546b945cba09e172a82ccb73061940ae071843c9c0f170c8154dc79b8e34a414c8e06a0ab44c431d4e6d9cda0752823c3ef0a85373620c80a721ad08fe8238e31047e3732825d02519692e5e337858a8b972f441e78b970b960cc2713ce27180941162e292c4a07f0a742e386e0a07300440b78a28984b328461f82ab18051a960118c248853077c214469f889a4b2a2bac6a50aea1a7a802ca2921ad3f5e86b801324fd3f460c68a289f9f25944c8890887d7)) (q (ReplayFast.packedGroup 6 0x31f2397c4d9089707b416443c5943626ac6cb8a188593038c4d2428f9496293c5228e451475054e14782c900ea01ec07f81531b290a3e1e282c903da054c1478123024243c21e2c2c903da054c14784d914862eec07190970afe451c6328dee859307b40a98449051f12940a742619c0e02541304153878a03fc25181ed026a038c225807f02a64e3426d84cf09b212348499097105615fc2c08583051e027404f80b90e9227dc20f8b290e5e348c4dd834504be35dc185428f901e3f1a0a9c3c5089601fc07f84a303da127426c8145091a425c41585810592054c0d691990ec205843898a9f198a0a3c524415380f60644072815285930f1422590970b0220ac0a284db09b2127403f83350946038c20e80b9101e2a7c7b691990ec224641648acf14aa294c99b85d916b62be2225c3c5093a34ec22543c582960f122aec55d1a0914268f1903505021cb428443c590560f14062802b016207b404680c3091a051426d80e310e608ec2fc8c7f1f423c2c8f04873878a07b426780c3013e023426c8341069624b21e2c48d028a136c26c84cf094607b409a80e316e608ec2fc900f068231fc65b888f050a4b8421d83c51e6242fc15a8aa518d221ca6cbc6c51b8132de69d8f9f1f412dce1a58a1293eb038c60f49bb9b6627d44dd488f977600ac0719097017215fc045843b235a223c86f487390e63aca532cc75187e32dc65149c7954a271c4f74a6194ca29b4535842114c10c460ea8b730621037e82c89f701bd26ee7688ecd1b46402c6fc49b9937226ea0fccdeb1d1a07e46cb415f82be3c348bc8ee89c57395c7428e831c9e09b47155031959e2b444e48acb0f1a41aa817c1a311dd3a960d088ee88e7060493e84729d1f3ea4190919491e300a410848e791e2239c4f0423d9926311c11e8c629ccf31d46488ca304da3232721cea51dc63b84747826d1c8531b6682824518d9329e6538dd70b2a399a80dcce30fcd2c1682b8b04970b02240138b84a003230c2854ffd959e25ac5298c8b148932d624184771cfd0b6e84382f105b5291e52b8a531366391c523491f8122025c48f46e79cd635fc72586e71bad092664c824919693e4e1738a849d531c0c8424db78c723672582c027021517463bb85d08e2f1c6438b8b048e3f08cc6c88ff90e3d154e07d8552862f2b3c6398355062e0dfc3ca8af4999f39ec23e8e848a432b2c562852115a102ae16880aa90e7365c6f5900b1d510c0e4398cce84eb0c0c13a4787807a1e1a5afcb5f16350016122800494eb03547c9431180c20c4214bc77514e909b614b826c9a7f0e1481b41858396061216ac60b05a91abe26b86ae9223170c4884159867605625a2c07f16891aee15a86ba964b02ec6db48758f4621d24f5c75313d529e63d18b2482af147c0ab445988f211624c9c0271325046e0e0811a903f10bc40f4a758efe34fa4ddca7914ea147c4dd4fdf874e4bec1d24fd1820603ec00b4faf8ece4b9a06fc30d01be0c2a7cec03d1f3a29527cace29232a3572473c1e111cd3e2e0368a4885ab0b544fb4c81a0620b7247bcc811ff909c613888f69dab2dcc1844dab9b56121c23c8da4969f0b4c86b48c99e3a4cc44644361969e0d845a9427584ea005a240cdab1db612046d34df79daa37fc7218ee30f6a369a6f9ce7b1b0e12047424dab9b563b7c23d8ee295f7124457d4d8f8256106a2cfc59f1b1e37dc2c88df29cdb130425f8e6c9ed7028c20c4f5b9bbe1f447324f279696105a6dcc79d1b7128de2ec8a369bab01242734d358e5648b21e5c3cb09cd25d63638fde91db263447682eb12e9336e24181cc999b35844ae8d7e87b7336c67683db199922a616f81c525611cae85f8d34814b22a405280a907a10dc61b883770e560c3269acdd5209e15fc69a4f1789964632776c197219d372e16c8dcb05b53b9e1a7834b0bf13b1612d8dec9d874e7c1854def817246c24efc41913be37ba760c00b214d3af6025841a96172c2c62b4e638c563ebc9cc4e1b867e1b3412f4c73938a256464589d29787386c16c48f78446005a418c24518e515761258c5086ab2a844bf8c8b15790c5e18b89d306fe2bd218bcacf0aba398c441887f06aa20c441b831711ee2f0c4e24ebb9baa38424bbc977126134b619f8d2c9cc7157419e887f191620dc55889c522462a8272dc00d0421394e2b383069c6f07cc7164e339cc639ac23c8e649ae315a46b84e31a30e229c21f4e29a17e012c9984c1b9de611ec78b42d78046306a0d4cd3b05ae06a2713c25f068e48b263bc18f18ed1da6168822304e21da237fc0bb0dfe0e8a712d2e711de034c06a83a29c2f097c1a2922c9817302c04f92a89bab42fc82790331e4e0b62110c22104bd373e11c8347046936be12f83470d99367e2a18c9c85af03ec08182d69af335e41184d7d9a4632626bccfd11eb5356e70d82dc96db478487448c99c2208c46c8803f0835224631688908147028c9c847f198d21fc22e8c7790ba1149e0ef88c889732c8c25c41998d1a149c5b684f90f01063e0cc818f03a9266600689989aa7464435f868f2349352679183329a4f12f4235459f9b1e167c2ca8ec890e721cc76084791d91333e7768ec508fa3b9a640cdcf19a211e466c4c7b82c6142a63bc00b222931a656889c906fe2aca600c9d515ee0dfc55f4b938c1a3eea5c5d11d2091) (q (ReplayFast.packedGroup 6 0x100c08680e3010617e41a281d30a1f0adc8f245078106284a201c0c5019e0d147d88345021a03e40f680e308762294164809f00fa46a2031c40300c50dae20d806380c60dac9a84345869e04341a280f916564dfa1a2c5070a1e03e4886834501c6020c2fc814503da0e8c478857f15b22e0a287c345028a07b458780e3010617e41a0850e8a0f038c07c80c503da0b2458092a909a6052c31192150a0e05141a28b0f01063872311c1ed059202f4062856d01c602640a28345161e020c2fc810d057e0aec986905d1ef1112e3028622868b03e41a280b1086a112c07180830bf2052c0868b2b25461082225c1cb01f207b488680bc868b072c07180830bf2052c07c844b221a1e141a28fd90ace10865628aa5170d0d1607180830396112c3c284d301f244340a581ed016215b42b38345060e2b3c50b8ae315be2b4c7af8420868b072c1a2478583da038c8ef444b839643a2041c1ed238e112c04f809d013602640e781cb021a03e40f680e30696053c7d884df0f0a00b41028a811e563df44a98263207a498404149538472413c2e68ac08f0b09941d892611efa035c77b878480e31b7447d801b00e1112e08690e900fa01dc1a58d9501f246a21d8ca7304c90436067810d0896401c1d8810d089603e407185f9221a074c65289f321324d7c2a3803d1dee1ae44df43b1889607b40a283b1005206721d8c10d01c617e41d880b103da023408683411f42254c63f89ee92a707b41d88145089606740158953007a2b824a9c10d01c617e21d8c10d0896401c071810d0bf2112c05c814503da0d041708953076210d47f891ad13de31fc7a0901b21110ec64a9844b028a0e8c0f682e10682038c08680f9235a17e421d89ef076231fa4a9c44b01c604342fc80f9007a254c2698435221a46b41e88ad692a7112c0a283a303da0b841a080e3021a052c07c91ad033a00ac2fc843b12a60ec678e88c91e820ec42818ac092a7137c01e8c7f15ae12f450b8aa51df9043622580f903da0d2c08680c325022cca45fc0271ed104361a5844b017203e40f6810d22262292432cacf14a629443db89b2889707b422584dd0591112e22590990896134c062856701c61cbc2fc814b03da02f404f809d01f2038c432803122ce280428348659ef207b405e809d1a7643fc7d0472fa226112a283cd8d0a0d1c7e66e8a5686df0dbc9a846b18ea21d2c9a8436f86de0bba2d0c5a11be90d1606e83448b1f011c00b450796122c7458b8421163d13f6777858f0b2e3b221e2c06307e90dae28383f6868b435497c844e86071764181406180c20dac4a98fc682a7029471440f981f21cbc03f8153200e03e4397807b01fe01d41a58d9482a703e4397807500f603fc6ca815309b607b426780e3028a0d2c2fc871f01f20d148cc834b028a1cbc26d84d900fe01d403d80e3017210ec1d1880f22a60d0478c8779078a38a456d8def0466161478643c58bf23c7463f8bad138d0d1607184db069617e40a281530e5e03e40f684cf03220e8c57c412599c60a7207cc0e3024a136c2fc872f01f204941a0919b216e048a092c0f9024a07b439782e101c60d1483490a3044e098c5d28ba686e7342c1228c7084db399c65041f984da32aa07cc0f903f24792130c36b1da907e626d84cf0e5e098403b807d1e3e054c0f680e3069617e438f84db0696098439780f900fa07b405c81f905660f141088fe91656160c3ba905906e631a21e2c0e30bf22a9466341f989b21cbc13080e3087602e420e84db0696054c0a58335099e01dc07c807d1e3e07b415c81f909fa127c07185f9066a2cac7b283c504663cc45678aed117e30021e2c41d078913f60ea84fd11920f1227ec04b09fa357a1e2c5f918fe2a941e28ace83f3054c397814b01f2038c13082b909b210ec05c84db069617e4267807700fa3c7c142847503da04d435893931e3a0c4463f85f9154a07e2311c5970c463e047bb46539b7e2b5a130c261029603e48cd426189b203e439781ed04c200a480382130b4e15fc2c18653166641a46ca91ad228e416402d8a4301c610ec6f782631f2a0c62329c72f0696401a130c0f9233609840a280e309b617e40a984d9099e03e40f6912d0ca61c7e0588af88ca70cd407185f9083a2a9456783c518fe342c78e8fdb0d620aa47e2426189b6136426780f903da0d2c8298261166607b4071825d04ca41f443292c9087641647ca40f98e5e2d7415b871f01c6136c07c85f90247074c50940f982462d7439782b50e3e194c59584db09b20adc0f680f901ce0dec1328e491c6a4df40a8841d20622bb65688aed15952dce39e8ca282471c7c39790690242048c8788b5d8e3e038c9af89bb959a2d6c524803d19411c7e0f684cf02a626ec071871f148602c47738af99e4e2e0a38fcb2b0e5e0adc15a80e301720e0c1d0834b09b21ebc773843b217e284c63f88c917aa141c38f49bb9376073c0f6872f099e072c79380b902a6038c7738b8293771cbc4dd80570f5d29ee3a68f64937707b426787af028a136c4dd826b10c616142c486e10fcd26ee1a5872f216e038c26d85f91376002c8448c7f138d26ee045872e934b097c8c38d9a92e7108456143ef87de162a496cdb316ba29ea447cd3b1e4d21ce47d86dd003621ca038ccd7218a165c03848738f5a31f447d897319ad01c666b88fb00e2) (ReplayFast.packedGroup 6 0x1b8414e8a09159e1c840b3c08301c6291452a820712d5010e19f81f10036097c0218d3b1f3e02f415f8a2908060e846544043867e07c48e3801b04be0cd405c807d02ce0ae47f883ab0eee1dd402185af03f609c476a8bdb062109c60f883ab0ef23fc421041fb8ed209c47ee8be2808707ec021422b9b320c5a021c0831142010c27e41fb80fe2cac10a8f3115da1074041910d093a0c5c662416780fe02e40338b2b067e07c48e3801b04be08541bd83a107063b540fd85af078a059c041841d159e31cc1aa81550431059e21a81f1017201fc59591c704be08542b38167002628a411590390b1e16ec0288ad68b1f020c0718e5309622a9c4c28ae3040e2b3a1e2c2b504460d248688be321e21e0c7ee41fb856a0dec03e807f165607ec0f8833f00ce471c00d825f042a107407183b7087615fc85f8e1b02a2086604180e3159e2bb46398b2713162bcc1038aac83f707c405c833f07063b541d082b500fa01fc14291c70036097c11d80e3086a44341db857f0b1a16047dd81fb0432386c11c8013207213ac265852d0b1e0f120fdc2b501720a1412f823b0582088c87880dd14ca02b40fd44598afe16bc90786cc85f31cf45f441fb8b7a11642fa82f91042208c79e87fb14e207ec2db81d1187917d66438c5319da30d43da8d0c88b33154677914d19110f1604184e508ea12c484b858d0b020f1422c81fb0ff2213443385bd0bea49cc9c38c228beb33a49108c8288b331546288c4f18a631246258c570b6e11622ddc505097e163e856850482cf43c411c8ca901ba3fe45c9816689fb01f403b808309ce3c9487882390b9a1eea210c0e3057214746f743498efe45a486842f98ca20be20e3c0e3083d037e03a8bb51e4a2b6a066c5671b19006e066801b005209540e381f1067e0eac3ba8779114e0d2410985810b06238406f8475149200f4136434983e2471c014820505660d240588a4301862d2c8f081f107561dd4058837714863fc40419021121a139a1a4cfed1fe2425c05c807700fe020c071843b09ce0c1e79280490dfd0bde878828f8106038c6ea843a838f033404181f1238e06067f884e8819b006c01480831772060406681c7096207c48e3917f165e030a0e3c0cd0302020c0f891c722fe13a2066c18100362ee415b802904aa020c20e80b90176071c25880dd238e0cfc88880cd074601d48e98f250b7607b421a8ad7007a0a3a0f6c08309cd03368d680cd0339071e00d80bb0302404c2c1857f17720adc01491c7017602e404181ed086a139488883a301e20d24792830700ea071a0c0c1810036404c2c182b70052069c1cb81f1067e3f2404180b920b246b4652819d011604cc02c8a5b0a8a132c2a1418180362ee415b802905ee388c54e8421096213f405c80bb01ba3fbc1d0838719ca2c9426081808843006c15b8029084213f652181f11fde0672210c01b017602e417b90130b062ee415b80290106108421a91110746241c1a483071fde071e4c281c7098f00f456b44218176020c8e384e88693130486a42f780360adc01481a70eaa1d3c04580551f66006c01482b70116095483b9111202616045dc808301c60e8c19f87e9098e0a74479864515ad0b3e3a087451d15080e741873f1d0901c601e8ead1d6238647578ea300e23a9a07cc5f505ee0a72038c65116c9006e00d81f11fe20b2200dc0f91a76006c9bd82a0803720ac22481f1017a0e847cf833f238e03e412a82cf04060b24265888f00e2006c56b4071815a0e5c311835310e5006e01e8475015a0ac40388cd7218a1b7447d8c7d09fa1cf400d92431e8e334a101c1f11a76112410142e58106038c5678a5514a6291451b896a859f07c42248f9f015a1cd4595838705ca0b24265888f00e10a860f382c884072d2c06280e3255107b604184e881f3475407c41c7a3d21b7207cc08309d23fc4062921501061394274843503e602f404c8e2d0ace15b407c81c722da02fc25e82cf060e0a8453141c7815a1cd43ac8a9d261a1c940388d2702bb0c1c56240f9810613a40f980bd018a10d42729215089234ec10191e116560cfc94f890d01ca12f405fd16d2189020e04180f903da057403d87850106057421080bf01c63b9a0aec0e3017e1cbc2fc870d01062fcc224809901362e2a05fc15d010603e40f681c70d2e03f407b88a5017d071e1a4858f02ba071c041807f200e07b407180cf0186023456c91cf0b0a31fc25a89c6838f020c1a4858f02ba071c041807f03da2b649268e168f0b03dc452458f8692057407c910d17050d26062815d8f0a02e404180f903da0d240ae87850106108603a807b1b2905760ae808301f2064e382892282bb10843c280b9010605143d781931eda020c03a80b9028a203c03f815d00f6163c5d6834b200e31fc48c89ee88431e1404180b900ea01ec07c81ed1b2a0d269c68992832705143c2808301721ebc0ae8d6d15b6058c0c9814b01c60d2c21084dd06921be4385843b025e2322210c78501f244341a580e30841254e12a90068f0b254c0a187848eb71de43bf875a92a7020c0718bf31a76302a452d38d23c2264a34bc08303da1a5a3c2c08301ee03f43c28dc516d91e16041807f16d9188e04c827f05aa16142c486e117d9171e2e383d48a0f48e48ee83d6880702647a64345a32a2eac8b9410d883e33d2041c0cf0a0e)))) (q (q (ReplayFast.packedGroup 6 0x38c0588c1e81bf02c400d80df04aa08140418d3b089207cc0ea809901363f4481180d909e610747f082b1013238dc58084491a76230c26581ed05f5037e0588d3b089207cc0ea809b1c6e2c04071825f0576100c67183a1053a0c9465440db8b3e02b466b8fdb218a23ec5e281fd0fa220043fe8cd30f82226c39e8b711d6a3adc59f40bb94c629b41818a6a816302ec52180b10036037c04180db1ea22d7c03a8fd102c907b6573833282cb020c0c040db8036020c03f92e701b2037c0f6802707ce09649c582b9128618ac08480770176290c05880e325924984112822b03e23fc47de8b4b02ca107c06d422b81060ccc3bb88710cba2d320f6c0bb003607b40418f5100ea079c6de802714862d7c5a58fd1221a08ac109857f01e22e0a115cf4f04bd07b600d808300fe042423a802707ce02ec52180b101be038c0f682b31fe207c47f68b4b083e2bb49348e4283db020c013807f07ce02c415c81f107563ef411587750b0a0dd492240bb81be006c0138083017202ec712811b03aa01d47928ff103d908963ad9043114e491206fc01b0106068408492e71ea2389406a80d303e20e845958b4b0cba068404192e701aa036408280e3083e3f8406dd0010a3233d200dc01b0e1a037c4fa80db1fe1037e06d801b04b2096c19a80e32592498406f851303e20cfc7f88fed07561de44538165096a2464172416580fe0ae42a19245232a3b0c96d905881bf006c071926101b6096412d85d30106037c3b081f11fe20eac3bc88a7096a246451d8a5514a625ac5ad83ea81bf006c071926101b6096412d808300fa0ae40f8833f1fe20eac3bb87750ef2229c9228ef91f6e037c5218fb309e2478478087ba81bf038c96480b920b20dd40b282f681b7006c06d844904b6038c0f891d51f3e02f4930809926aa1ccc67340db81b6006c12c825b066a475419f80df01c60e1c9308a9f0449037e07191d524c24b240f880df04c202c45218fb31f7a2d2c4fb841f1652295c67d8cf90e7a0b92130c0e3017210ec82c89a500ce0dec04184e700922ed41cb8a5b0a861464149886481bf038c8ea926101be3ecc7ec89f7044b1c8452440dfa5d6038c8ea92611f764b240f880b9083a4bac4889093044a01ec03a91d301be0bea112c567072e32948698f1708e20c4206dc271056a01fc03b807d0036096404180e30e1a4b2419f83a116560e0c185822509d2139c79280db01623ecc81091e081b7038c06d843a844b038c964830b16563b2c03f807d25d6273418380b114863ecc8bf91e101ca122c1308224860f4bac76580b901c627340f88083060e139473683119ca62b12183c41d09960bee5518ac3158e39145424271a126006a0acc1d90f260562130c4670a890896344868d05f5081e3b690c881b702e41834043959610ac566401b808603141038fef040e01fc03d81e70086006c0588bf1044a4aac19f825f245a2e0c12f80c323c2290c0588807030a0eac2bf85870eea036c5c04225840e010c5f8801b044a34b45c14225840e01ec00d825f0086079c06180b114522fc403f833f074208ac1c28ca908b23fe429a83b8840f08947f68206844b4754112422b816207c47de8e1a844b0cfc0218a430162006c12f822b040e07c41d083871f7a386c30c8b530b9a1d3c39282250162290c5a5825f042a020c071841f04e108ae5958206844b02c40f98db91fb21f8448942078086006c1128207045607c419f83ab1f7a3ecc12f80b10eea491c0c283768457081c021801b23aa43e41884207844a010c00d825f063a07c47de8206844b0cfc00d8225008608ac13043119486020c0f88ff107563ef47d987771a5a1eec8f04261a3aa097c10a8a4301620cd404180e303e23fc47de8b4b15da39cc20f8317198108ae00d822500864754058825f03e23fc47de8a291a5a13f2112c33f0086006c11281f11f7a34b4521819d00562e0a112c0430036475412f8a43016243e404181f107420e0c7de8fb31c3628a465491e11ff20394231846709c908662718863053907ee1e18d0c81bb36ac24040db89260ee2045cf8f09961922030c31f00c20752021c01b066a020c12f81f1238e0cfc0218d2d008e027471681fb1fda0eac3ba877921a203740458ed504c23fcc06d408b83e2011c1d587791746022c7f685cf2526027410a841d01063ff401e921709d202942588bb51922144c115408b813a00ac0458bb5014903760f88e2d00ce011c2e79293013a085420e80831e624554878807d01ba488c7c6899f159e0d546398155062e08620fdc0430036097c0f88d2d1c5a0e841a485cf228e029488b93850745010e19f81f1238e006c12f8215008607ec05e8223830a0a440b3420787420d820b3c167159d07ee021833f03e2471c00d825f03f63fc4188820703e207ec1d587791fe2010c00d81f101c6425c2bf85811bde386c7868bba840f07c40fd83ab0eea3fc4021833f238e006c12f82230622038c10341fb80860cfc0f891c70036097c0fd822484e33ff44cf8292844b085422c9097044907ee021833f03e2471c00d825f03f609c2188c215083a020c2638ffc84e30854112cacf098e059a0fdc3490036097c11180e303f6081e015910d091a12745fb8e29087507ee021802b22220e8c1a4801b04be08941d0833f03e2471c88683b70b06085404184cb0fd2) (ReplayFast.packedGroup 6 0x154c19a938b0ba21e2c3ba877900e2143c2c586131186028c7b581d5083a04443898e2b11da41d455d893a83030ccc15b915d25720602287c7290a2232bc286445d832e068c013855322922f0a21bc4a108b90cce28782b706661db4214d027127a0d42199c50f085223bc15982b7004e01e478c8f230eee1dd419991a5086d10a615b82b30a1e23c42bf8d6b201e42543ac80270eda068c0c581970aa635cc90190bf11ee10a23b6c8ef0a1f052c287476988360d823acc759056e4a6a3acc14b056e44f44774755a1ca015402b8f590209041e25081068ea301fc7b1474f807a31046a382ab1d051d166a4833300fa11223a0caf301c624ea397c02301e63ffc1d746ff8fba168c342906285f72a3c17d46c99496245c5228a551e0a293a1c2c02b225d06de0db8a2c80bb017416a81650a8106b60b0838503591a9605882648d2f495c4d5442583c21092080c60f228e13bc39480f9020116c680785a709c50c7e1708059063e354a1f6ccb1049e331a039cf8910021f043fc884d003a180c02783ed11be01cc27585b08d1b20ac150468b8bca09920a4c0830292050c855465d9aa613ca28ac2570a2919262d1924e89c7138c2fc46458e1a4d32314c149117d188e12b8ec121ad186612d90a68b9f169c12d90808b9b066c4858f6c8b7b370c0d0814702821a922ddc8311a190dfe38c837f215d16de2d18701093e141c8c945ad97a23844543459fa5c646ea2c7c0f717cd15864ef8fba8a6b1ddc9a445078ea21d2c3408b9689fb2f7c70f44f1a1520a8612d82a089c7419407044c78b364182240c00f0026415c9cb44678b4a4192231c3b3076a15fc8394429930a2c745848b1f128e10a451344599c6632d466740d381a60e8a21dc01d18051086567896b14aa28ec175891681b7020c06d88608807461c22143eb85c60e5a1f3c5a3053a03d435a43c581064dc21e1cbd721210dde2198f6086eb384c64c4361a05610ea182c34d19950bae048862d05d6207a111c349196d040e0498feb20ce1f1207dc0fb01b607c404183ab0f46040c1118099013602748f08a8101b20d82111c1f1017a01d40c58a98820707c407d83ab0f46036c18291e10186040c111430583e203ec1d587a31fe2020c8b840fb94260e3c0d08bf9060a0dd407d822303e20d0c65b939a86eb07c40d080bd01b64782182c08303e2068405e809f013602647cf838f17f2284c06d91e11502036407d8ba11af20d4463f903d06090d865d083508447020c272413983c2158409c411b8922480a081c08301b607c408d80fb06a247843d180bd017e0eaa06dc22306c2040c0138d3b03e211245a580bd1f3e00b4017800d0106038c1ba828516560afc15d935508063c841a883a102120e0c91f85850b1217cc09284751cc631fc93480da86eb0d8407185f906ee0dd21bcc49122ed0dde1b0802703e202f469d844916963e7c016802f001a002c04180e313ee18641e485f318fe27bc01e8cad06a2141c56b437586c2009c7cf802d01c60a444968a01193d0d86081808323aa3d8c00d422381c6009c0818d3b03e211245a580c50106042426b843a82073fbc081822306ab475435c801a844700b4013931702063fbc1118f9f01c61ae45008345a2da328a111c027005a4c5c0f887a306863c6c65b822305224e6c4f743178522298a08dc0fb020607c404191e1017a046c03a8e2e86233d8c253892286170a4465686c906110c1e51d8d3313dd06ee0dd8ae4860b1b4c555430398ca4d5a17bc77919790b96071929c8543095c07042938ace40ac9544271839a22ec6ef426199fa0024609422b925a327a112cf1d11920e542644223889202f404e8618824b0c9409241ed81364e3a0d7d1870c86354206fccc7048a318205fc1a11c4902ee3898e428163475400d40718eee4bda00dc01b00e202c42248d3b03e23e7c0ea809901764e2c98b80e324c209fc67340bb816201c469d844903e2075404c8f9f067e006c05d938b0ba6039c19a80e324c209fc148808301c629644db8a6b12de29b408b81d90f264ba205dc01b016201c469d844903e2075404c8f9f2716038c15f82bb08060e0c9aa8a390b0a0c12038c0b1018a006c06f80b100e2020c150810880e302c400d808301be04240f38e2d00e2038c77880bf005a084c9018bf30b0227dc0f690c10c5202ea05fc01b0106037c0848ef101622c0412f904f1fde02fa06fc1f10162037c16441658c1e09fa06fc0df1fe1056629b876081bf02c400d8d3b08920594038801b01be00b410985810162020c08281591f3e09fa0acc0830036037c279862b00e200b4109857f0b5a095405884491a7607c419f83a103aa2d2c04781af015e0b2469d902d1d96107494984cb0f5a020c0718a6d14c225a44db8a6b147e299c52c815914b906be69d808309e60cfc0f882551d960e5c1bc877d0592020c81180d90c5600b4109857f0892107494984c905f50596345816517e5037e12f82150162112469d807103e20cfc11181d480e302c469d801b0106037c15f8efb057a00b4102807102122664901910f03ce06bc8aa8943068a07b4595853c83db079c69d8567035d01c604181a9204613cc7f88b2b057a036404181a9020a250c69d81f107563e7c3ba834506ea4b7c28c8c6900e2324206fc01b0106037c1c7810882cb02647e840df81be)) (q (ReplayFast.packedGroup 6 0xf404d80b9013207140e5806707920a946ed8de31bc2193c092821d055e02344978184855f038c69c41258132027404d82850792099c01e809f01c60dec09282af04be205c505877314690a9614287211f9616042c2809d013209ec01e809f0172073c0e281cb16aa0eec3a4802b054a4784252848d055203941af8cbe8a9f166c2ca8e86824b3f2c2c2809d0132059404f81c50396038c046818504ca1a942a781250ea63c821e4c23b079231fa2f9c7d50be50b96172844489c312f48d0431f8ace127c1498407063e137c27087010dfa199c1e2431f8526101c18f8567093e12f426284c30d623c3c3b689ff0e023d5c3788ecf08891db624f8567063e12f4149840709861ac478784091b611ac635892a289e70ccc041807f09e51d6633186610d6d1bee1cd8f088dd74bac042404f855a180c0278fe7228648ba36cc2ad08231cfc2cb84108daf38e45a0425b84b6456232fcc3519560c04686465d88be31320a4d09909d1041e041844481ab021466f808881a7009c0d18149020e035406992628293068c0138148811b023484745998b323e1a1a2c58706890c1e3ba8306849b1e7412643778f4a0dda2c7c1210b1d12de1c3929881570b4c25b403f807e02aa2a7cdaf04c905be2c3816e899f3f5c81d4461871e2eca21cc0271dd90e561ca844e87cb389c13243d78ea623e2198c70106610e660f38bb4868b160c23042cf8b0e0b3a183c77f0f110b6e7f88d98858b05543c7839d1c8e238c32a82c507c9093639288cc842f19a496185e50b15047e3cd824c80a7014c8e8863703de047c41d84390cd2033c1b084d924d60d140f1c1ef023e20ec21c805323a218dc334836109b249ac8fa932518be3f8c067916d0b75047e99291f500a6474462f8fe318fe23cc80786370c6a047c105800b07ae2b5a0dfcb6323a1049e78d83830111047e02991d109a62d8a029c12711ae4c9432e8db507060c1c08f84d323ea1e9c15a8053207641e4142864715da133c2a3861f05e9047e9928db50f4e47d421c80cf0cba049c1c188d70dae0c1c15a805300ce0a1456785d306f60cd4071811f06ee06fc2a786d90c4e19ac849926309b23bdc2278e5315ca1bec55b41bf92ea286455c8aeb155224dc5458ad50e321e3410b82e70cbd047e56780e30c8e1d640df876f0ee2189c335841d023e2ae449b89cf22662ba208fcacf03c6286c49d8aad13a62a3408f81db05ce02443de81551579078e48081dd03c623fa0dfcacf12ea06fc2a786ea80a718e402982da837f2ae44e78ae907321c640aa81be8dd72b3c3c68785159e1e344ba91f924f51b6699280cf159e25d40938db5070619742e98439066a47d43d380e3027e0ddc3b686eb14322ae455486d915a91bae3c686eb117a47e43c2ca1115422dbc541476d956224fc5758e0315b91d6607189d715ea287c558893f15d6076c3ca890116de10747cd8a908daf47d41e143078dae0c1c0938db5070619740678439066a47d499280e3027e10cc5598ad10df7284c5618aa30db32a1456786c70e321e3410b86310cbe40a417384d3126d1b5e0678acf23ea4c940718a1312622a8c4d08aca860f47d43d3866b0c6a3e6c6da81270706033c21c81ef0bee169c15d81450255049e3d38db5087207bc8618307024e19ac7cd8939052205144314127819e47d421c90c3060e26540f78661024e1afc390412781c6049c3d38f1b0111049e33084391b6a430c06791f517ae0c1c4ca87a7264a07bc148826b0d7e0d9c14e86f7024e225c39980a90d1704fc1b04037909600dc4018dd11ca2086c69e4307819e2b3c9928a4501c6245c8fa89ef1342294c09f903b1a360c1c62d465da5c2292421c8db525c2430c1c38fef23ea033c3d381ef01c6265434590c3070e3fbc07186610cba1afe13e828100de214a345c66b1f3606e432ec089052113de27b829c8c2718dc2e8c0e31291154e16189f283f707ec67d453b88f230c228acdad0a2a35bc23d8e088a2b11e42438d668a1f3ca41324465893a45fa22fc021185d117630192970df621342178f7e87172a5c58e89471642298c7758b02816b10b48fe80b4864f0afc1c582ba863f100414943118b4e1452178c599187500e62c386d923ba00e418742cf8dae1192102d2851239080e4d98fbf14d1064e73281cd1bbd0446253814b0326042207fc1cf065e0bc205dc089004e021c02d84a109222c6c51e8b85039e32140cb81a10222129c25284750a7603fc8b7916b129202ec6a9831f064e038207fc4a7034214ec013808700b612842488b1b147a32145c2811108ea03fc2658131171e354c05d40ff83422e140e78b1b0942065c07f818b02221f6c804917f09cd044608885bd040645040444203822216f47f84111a2ea04420c0d08721121a2c11c4111811229dc7fa844481cf117c167820280e32c3403880e702862e12073c02700e2401c08881a10d8644dc2c1933f01ce3fc435f84e908ea09b408881a100e2401c0c0913d1f3906066e58255204d04460448071804e0adc19992b90222046c0384111856e0ccc95c902e80e3009c15b833301ce457495c831100e1039e95c833f204e041427980e680e30adc15983332572197403840e7867e1fcc5b54071856e0acc3b0818108ea0ccc95c8ff1040a1d6401380e711de062c0cb807925de11748a48eed1e32) (q (ReplayFast.packedGroup 6 0x26045518091073a44cc41a811715660bf42239195159102b64bb803d1492091c056811380fe044a056c0ad1391044e1c781a8815b3874041898123aa2b3c56688f31656091c0568fb1253e0cd419f8ad10bb21e4c0898717150a2a8c564862d0a9a1bea089c4cb0a5a45fc21a82fa815b2b2c5958ad103b207c4056803d0a4a18ec542887f110220dc7e0813915460cfc1d2838315660b14891818720e2044c08a8aae827318ec44188c10c5a221c43f85250a961e4c19d88350d8e045c5e385b323f23cbc15281390b72175c38a882c848f00f4524824f1656091a127c26d1402093c595838f1e724bbc07d8b4484db00f48ea826d1fde1ae447980b125dd09ee3d48bbe84db475404189b312b6276c4f28b2b13ce1a6408486b915fe30e2127c2e91359091e0b880830486020c08481f1048e30e48b691c71c39091e0f886b90d7a471c7cc931f1d5208cc122c0071425090e4c081f981d62b120edc21511a107468f3879b1e86199a0d8d0bb224505e6144817f036105ce200865881bf0d84172841a8167218c16f8bfa80e348fc6c740358106014c4934007847631fc059803d03f200d400f8071000e091406f901f0ca240640bb8843136a319c4138c5905622fe48b3820d206a30742dd871d06a60c0462e40df8166001c12281f90b2601c401a801f007a31fc11d80df203e194480c817302ee210c4238845136a15ec63388671146226c62c81d10ae616ec3a1909523f631b460e800f092a31ac944938681e7014c1a8400780e200d40fc80b318fe05e41b980df003e019c01e823b2032212c3ec87c303b616ec84a8c3520b648bc00380f283b74064422889b108e228c01e841082f331fc0598c6f00e200d40fc823b203e40644218f3d104e4adc64382b117f2459c106820b0b021c74006835b0cbd01c60fc80b318fe01c463782431352076c61a848908fe16ec0bc8cfe83b708ec01690950b7611f40858cfe80e307e40598c7f0476093c12289a900e2307401690950b7611f40858c6a80e3122423f85bb02f231aa01ac1f9016631fc11d803500e209141238bff091200a48fd85ba80e3076c0fc803508ea02cc63f823b182a00a48fd85bb00e2122461a41f9816631fc11d81f9048a403c63141f998fe08ec8078cd4806b02cc63f823b03b6037c01a8247182a30d484a901f0b762fe430a84f303f2321a123c0b303b631fc11d824f048a26a45ff8c1d17f20ccc279807704f5076e0598c7f0476076c12290b717fd076e63f823b216e305201ac0b3007a31fc11d8035182a00a480f91fb0b76185439f844b190d00d6059803d18fe08ec2c9824506ae2ffc422889b0c2a407c01a8c5883a31cfc7f385730af6176c34d41798d0a439a059cc7f0476316c64f82471352403c64981d11946425461080b308ea11fc64d86850e7502ce6508c9f18fe08ec0e88ca323f600a46019167050a006484a8c21201e324c2c990191086212c4228f3d0f86226c0bc8c91056231d428b880d136a2ec492192270166076c0bd8719203a02443e341798476403c649901910961f0c8b382850b2605e491780070e5d074611d8c7f201e324c34a826d184212241dd800f0052300c650901903a221142bd86710cf219dc44d8c8d19360c3c1a9880d18ea2bf464882ad1fcd074664f8c7f0d2a09b461083bb0052300c11d8c5b201e324c24485930b7240644218847108a209c0e887f51146226c63a8603192e113481a820d06a60c04646871d0db23242226cc7f050a11321ddc23b18fe403c649820b050a32841dd8c0305660adc63a8c910e7e112a1ddcc7f0476316c64f8ca104160a148078c93091216e480c8843108e2114451889b0776074463a844d8562104464843bb98fe08ec1058ca1201e324c80c8843108e228c422889b0b2a326c142857b0cf23f9c6468c911ee60ac41a9880d18e909b611d8c7f18b6327c12389a9201e324c6518bf9005a1134650826d180640644218847108a228c44d83bb0b2b0a1464f859118b616e463f86770eba31d41588c910e7e1a6c2ed857284db2fe415982b709e609b2226cc9308fa0eee64d810b8296046a038c02700e2020c1dd810b0212065c22643c98c6e468c6e642af8b6a1fe2034c4831871007600e821b0c9a1fe403487aa854b0e74448421d805642aa096c7030fb904960e28125102200a410e91e1039e072c09682a484bb0d3412e42a58e0a0976958900c824b00a409280b1042215fc8f0809f039e020c3a4934f1fd23fc43bb87ba824b2d6409280b1216d04965ac82b70052478404e81c50396404c85b81250afe0974366421d854a0abc10e83bb838a0a941d242af81061d4436142a5822200a48f080d7017202640e280b117f2084485b857f011a09ee041934f1fd20d443bb8744843b027401491e101ae026c0e782b7226e04942bf931311c9059604e828500ba00a48f0816512a60874803825d84ba02640e2827b26022daa13dc32923aa073c04190990f75097604f904e843b07140e5924d0d990596142805d00523554092d0072006169c058826280bb0a1404e809901c61c8416a8fcb02ca04942f9821d04ba0174930421d81c60274142872105aa3f2c04c8165024a17cc0e7818504b2087491b9260843b038c04e82850e420b547e5809902ca04942f9825904f607148594125850a1c847e58585013a) (ReplayFast.packedGroup 6 0x44c136405180d60144595801d22423cc405691d513022a8c5678ad115661c640718acd0f1e03a413381f1013a272406d87ed1fe22b2a074c6c70736014404e90bf21a20b645618627042a154418d40db80d64d14028406b815a0144798801d01b60e3c1c88981126203a41a68b3100d503a600e805122422a8c567833b0d8e03a409f8f67159903a65678ad11566272401e8acb15da41543f8865116f902b600e834b0159036e00e92b91302036c5668ff1003a457402891210c721e9c33592dd083a08545518acb19162b3a06dcff1159600748ae80511e6244842a581e101b6461c0ba887f01d23fbc4e4893115462acc5618155073642c2074c1e102ea21fc3cb854b159e2a8c5598ac315a21b1c8de40db803a4574567801d0c8e0854028912122ba3fc406d8c8b1545036e3cb8051084e2cdc2188657230e076c4a0406b807a01ac9778a4880d702b403587a301b501ae056806b01b7260484c801d00a244845678acb15462e3c4ab406b815a26044e48051003a44845519099159624c4216811711e64a440288f3112621b8c1d681c503820e9c6349099015a007401e80e90bce17b42228be313ba19c406d86a9099a02948d1806b05b20b7412b89c119f63134752845f118901ae33882b1056a3d2471d83450a3235647718dff00d62312074c11711e64a440288f3112620eb40e283a718d2426400e89dd01b61aa482682dd0562099206dc1f9163a2d0c4f840ad83c6014401e80ad1e622922056c03d1492033c56792ef003a43cc3cf878b222601448908083159a2a8c5688b8f15962acc4e486c70a960dfc5de864b1b75007647980e900a20544056801d04de055a056c0db25dd00760d4826702a2107408a80e901b6007405686e3252204e413c41a982a203a40288157a17e0d820a8c01d00a23ef415241398bf206a208ac37b01d2036c00e919b171e01441bd80db1fbe099c0a88f31204e43dc08a80e904f20924159813882a3036c00e919b1af504e61bd80db00a20af413790f7204e31a208ac37b01d2036c00e919b088903a684c80db91e603a406d80511e622aca074c01d1599036e47980db022a2cac56840db942602b42ed879306a603a402881151f3e019c0f8809d0dc60d4400e82c1007a1cd452489810eca01f403b813918d2272406d8f2321e2076454d92cd1592055c3db869515963fc485b82b50bf217d209cc1f117ba08b43bc8ecb056a0eaa08aca13003a093a074ca13003a020c127401d9426014c3d380510c7202b4371803d02a24a6c1d681c5210e3d74139801d25220ac435b8bc908ce310c65d8cb322da11d44ae401d80a21e9c0a883ad038a3d7413985d3042a4a6c07181e9210e266c1bd8053027202b4371803d123a3f344b78a69136640943ca8be12376167c8d789a701d232e46028883022a202c00e825084e71f8c02841518f4e014483f80530f4e014431c80ad0dc601bc0a890c30c3208247988351001e1dec50a41518f4e04e40288151217e0ab20a8c03d14921e9c02880e31f363bfc02887a71f361074071813900a62ea447382731e62099c31c806f0ba602b437182d106a20c9414e8711058a0dec1cf81d502a20ab41b583bd10a20f84583919f109d0b1605680e300a604e415f8067066a2b2c4c0899112610ab61b08f9a827304fc02840ad855a04e401e80ad129e29bc51982f305d22cf2056cacf019e0ab40568051007a0b1431c85e90bc604fc16f82ed05d227cc4b78a6914b20cdc95d42ed8c723ee443a92f085d32b3c15680510c7202b42f485e3202a475c85f918704e621d478e86cf0e5238a216fc41d129242fc43a8d74858b0a94156cacf015a07ce3868f98827304e459588f282733fbc56780ad00a207446bd92910e0625ec1c88d6b03a222a4188813883a318e46d04139a14a2e6c7aa40ad959e0b1447980ad0272074416f80070106014404e81f325d6135c71b904f0d3e443403b82ad12660b4c174895b04861b72174c0e300a20b0401e86dd18fa0f6c45684eb0a8a07e44f189e713b6177428d8d0485bf014401e915514910b1609c805111e60b1447482ac858b04e47cf8050855b014486882b5269d074609c81d109ae020c028803d13e638dc0f9809d0eca26b44b38a270d3e443407586dd09a202920e8c13903a228cc028809d007a27cc3b289ad145a14940718a2f0f1e43448708267144609e432a82ec83a304e447480508273284c127937500a102b605688d3015a04e40e882a59426093e49882f3159907463cc8051114e2cac7f781f11f3e3fb498f81ed0692243a0d4c1d305620fb209cc03d027229b2056c05111e618e40568139967628c41798b2b129902b602886410c7a4bd44bd88f280a306a401e8a49027202b4028830515a10146056805300a2093c1c8933909fe0742127c13915a1091e0298980827302b402987a701c600f409c81a91262292454289811596235c0ef92d31fe246ac4e48051159e0e0c551866b0f1a2acc363811708661c640aa8b2d158504e609c81a9815a038c4988f93142504e60568139035222ac56741a9827202b401e8acf267e0d3452489c926160e0c9b78ab30d2a233a09cc0ad0f4e038c323803d0dc60144335841d027224c452488d7070627248998ab2827302b43d386e300a219ac20e805301c6191c01e929b227a0cfc49889c9150a))))) (q (q (q (ReplayFast.packedGroup 6 0x17547ba84eb107d0ab600482a1040b007461f4181985233441678cd882df23d422a40f58bde060400480f507b1051629b894881eb4e742f280f101ea038c0a240f586ee3802078c0f50ace00243d2816f060217bc156856b06ee1794071822707b240f41e784bd01e2002c2698a750d96251c2118b0882df03d40718fef02de4ce4044416f801203d42b385ef0f4a0ab41bb852f044e3fbc2f580e30cd6418c7cd856b054217941ec903d079e03c40b780111722206c148820481eb038c07a827386c205164a4822681eb03d42f784df0bd6179431b81450cc609cc14e86db09860c3c0b48fef0a7903d62f585e50e5203d429e41458c6e137c2748be517be3d841e6879b0a8e14f40a284bd09ea104a19dc5eb0bde0f9c3cd921a862f008418b433387821efc90f4261872a113c4148b67097e1412004cf2d04761a3442d9093216a4e848e0847504c23bd40048c17182230645bb8bfc8013002418dc01d19350c5e5c488010fae1fe443385d523e2147c7ba4261a126470496093a104c2216a167c0c90cee402c22a813511e909ce26f84bf0d1221a427b425790fa09ca113c01d193106063d382ac8293198425385ef0cc63462098d1f51e5a095c2f785eb20da038c0c08149004e02ec27484e506ee413c11383d90cc204c2113c7a5004e038c6a582ad026315bc0988dbd20ae32146ad83b0829317bc2f5906d0292060479682570bde17ac83685e50942129c2b18f8309221284265801d08ea08ec1888f5b05c62e344dc81c11f0906062f785eb20da426479682570bde17ac83685e514fa13a42738475094e158c0c04131804e089c0988f7d05c22a020c0c28504761e9c171929b171a0e0c0e281050c56060415d88b708d23df411c8be3059e146400e8f5a8303038c97688151efa0602188c03d18490c3e1b081690a7d0c1684c8360860317bc35c42fd8b3a3832061c05d01850bee2aa823485e71b4c27740ed9b0e377c73d854f01d90bb66b08d8b0552309a174c2a9245503b606480ec833f067c37d42df8ea6348214fcd8b090a3a0a0e3c1c7053e375a0e3c025004235fa060cc1b1e6e3bca04fc0c1013e071a145c69106c109ee99f80888437168c62241bb832217320d6c4090f5d01160228013004e062c0cb88d4828f168c33184ab0fed05060428141028e0b820d5c70d04a1067e00e8b60833305ec32d821a82e74a5c882885c82cb4a5c7998598826f02dc883813682c32d6c566415f83ce05920adcf9906710276299809c828b058c00081e522fa2b041ea840f112d013e6748d031a0230c4608804f198501c61458f968003079404184d909a622bc00081730ace15b40a28121033e056c886882b23820ed41d98979172a00342c081cb02c20fdc038815f11e607a418b415f83ca067c00084d902e6159c0ad897903960584457910d172a05141da800d076616041fb807110560aea0adcf3902e6067c219808303ca1364269856d028a04842b3841d000222bc26e8fef0d72394c0ad90ff035a29340af93310331057e7db85850375056e45781730106079426c84d30ada05140908fef09ba1ae4729819f0866159c00081ab1a7e09ec0ad815f16ae4cf213dd331071506ee7db8d11025d067e0b9808300a610fa090c78108d6102c21f8639024105160b9856d0ace22bc26984d903ca020c0b191cb21d6067c0dd81450f5e0b8413d844f071e120213dc50b080a40020ddc17303ca15b41d6419f8efe2fac1ae419995122adc0dd8ae282e705cc02984dd222617e20b9c27b0002134c26c815d9706053c4ce83b4829f2e0c2bc8b988243222c93e846c80030794269814f024215a47f7853100023c6c0cf414f8242134c2988569115e13740a790ff02bd053e45781c903ca04842b484d31fde14c40b0819f029e002c8fb856702ba072c26c819909ba45ac1a5937f1dce2a945778ac482bb105c1e786ef02c23fe2090c4d303ca45fc09081cb0812105a090c4d322fe05cc2b684d91fde07940ae81d5120e00043d78121080e113c2858a0e82bb45fc2b684d31fde05840b1815d079e3fe4377415da2fe15b42698fef02c2058c0cf8407115e079426c800b076a1e0426e82df0d6a057216fd17f080e22bc2b684d31fde05840b184dd0b063fdc87f903e81db0084076820085b315044ca4071a66201c2162c7a50ccd0ac619a82e2855b352c33542a58a4a0142139c05309d1059606281650185090e12189da84db28a4487425181c602c42fc424f807a185c2af41e99be607a46c28479187108b6702817b1acd081e7fd8c390a7630ca0fcc8531be107a66f9847b090e39fa0f1c79b0e4a19ba0edc70d01c1064e779819280d3121403441d9959e245c52a8a451ece25aa05bc1df016d06c61fe8d36835300344994187807a37841548e8682eb23ac14441578efa12a20a8c5d1083d04e638183c2822f014c77341158d164872089c01d193d03a600e85f9193d02b61a58981015a3fbc0748113159a3fbc4e4834d159e1e4c08a8ac5111a1a54058411583e200742658ab5158e10d44b94113869a2b3c08a8113159904560f081d913c1044e19a801d01b62b2a074c33f1545036e33285d90856081a056c33f15460d2c4c0834d159e2b347b38930803b0074479409d9c520d82035cf65232d01464408fc110fe20dc0d88186803b0144035801d02e2) (ReplayFast.packedGroup 6 0x30dc68783171a0d09862fb80090be1035601580d4806f0d4c0e38cad0f0e18043508037075d09266f2895d1cd508c6152863a82bb168c25784e2802b05745c1814f23ee0ecc00a84f9001e160c14d4225875a3ee491442239d3a0c5c6f3421b8c92002486541478012051a0e8c21b028e17143938996821f083c27140a188562092001c003000e1c3411d8007021e08fa001c23b0f460284001839f04623d140e881c90396088c4878c0700160b4c62f86430492134411289ed05221b22124c1d1014208ec3d18003073e08c41118c070c86317c119c01d01df107c077423184d23fbc42b4225996e3db48d64223839607243bf81f905b9074611d87a30142000c1cf8f1d04da3e8411181d11aba09cc11d80a100060e7c7d08f1d03a2357451482370afe1e8c13682230e1a3d1400e813f09a21b2456b90970621074611d80a100060e7c7d087a304da088c7a2826106ce074409f84d10e421b220e8c0a100060e7c11d87a304da09847d0822304e503be1b08c98800708ec7a28f1d01421e8c1d681d303820714852903b00260744077835f061a421c00141d183a642643d190a11faa0e5c6ae81d11e06089412440efa07603bc3bf8367208903be4af87d481434d34382934d047619140038f1d01420cd43d183ab03e2071478c8ff1019e007465182310cce03bc220841d04763d1478e8d5d01120a2448b8a4512d628ec2938a54846308ec0038f451e3a297c62f8d910eb624646ae8a57148a294c4b58a471e061ce48a840ef883203ba050d34d0e1a1e8c1d581c10476001c050823304621614008801304fe0dc2050c23b000e3d143d183ab03e2070478c8ff1003a0284150823700260dc45048b69232a410c13d8d9e854308ec0038f450f460eac0f881c51e323fc400e86d10b9215547d482dd060e1c9c13d82db193903be077829f9e06326213dc9b9192230fc15392a484c323241c38261217e09a61198fa126322f52130c61104d60d9c13642558f464d8211ac90f069208c2112cfd52132110a0edd1ad212e15fc11a41b59d161b9474341aba28e06ea0aac15504d24462081c11903be040a0c9c0090cd1040e21181028317002412f4189a122168c3cd93a8820f426402981068303038c59a91d50f7104c60718b490ef206ac7ea404581c604c413d80448263011400481308293148464e40df966200240c491f2808b037c9ba87a101c639548f386670c66011438791b9221a03846ce800b0022270a022c0df26ea395407180451736373c12240f58d2e2592022c8d70089037e386818106090116071804501ea1c344798ad700564434897808709ae015406f40f581c601143d08149031600ac88684a3010e135c07a870e8317038c58d80e11b6e1e84333814981c6415c3d085e30bd2424c33087d50dea038433f8149036a050407f9086830301143308691212617a472a87a10faa1bd439480f11c52106c0e581c5200a03820abc7a101c613440b641498efa055c17741418466133c48a4131869a19f445540b58f2a02d2080c2551c21011607187a102023cec0228131032e062c515877f0282038404a904f098a0da20a0c7a10e1a199a098c10101c61d52022c6d1026201145cd410182021e8407184d7099a0b9404a86672126076a080c0e3221a040400992631b7e47cc3d0801302620a7400791531caa3fbc33391470bd21c34903872901c2039407c8eba8203050488687a11b7e04c414e81490012178c2f4903d0e1a48148a380e1044a040475d41498f4205046df86668283038c5cd88d7163504c63be86d30b8d03d63c1869106c217fa078c29d0e523ba206cc027028223ba004c13101ea007400482a1187e04c406c818101e208ec32387d108ea0a7c1808735105d04c606c80090262044407040f5801203d45f2814901e200f40c0823b018207341ab414981b217bc37f848f067503d601e80d9030203c400482a10bd617bc2f2823b0c8e198c33081490436071c2fe80f50326378c6b08485061e240a0c9c647047617bc078818101b205242f286610cc6086c2fe8681007a2fbc1ae87fd08ea0a7c44d91930e6a20ca07ac5fd007a377c7418bef0ffa226c0c988330e6a26ba06cc0f104c200f464e8261007a06040788009054217ac2f785e504760d6c07a866106ba363422c81311a3a03621aecbef10022124012803d2022328207ac35b04c2060400482a1047603d466d86a081eb03c4130835b050a060411d80e3011245bc07a806903990d6e1308357807a00241508c3e84c30024150826104090d1603487d084c3098411d818124ba1ff444d8647068a3ae400e8ca2868b03c41a2801d1d090d16323823b030249743fe889b04c217bc3e88cdd0ae509860788d070476060492e88011092009417e8d0e81b3124406c826109d10c3e39a875884c31e9413042cf8ffe15ec3d942ad8e7a2b420c0c009003a324a07ac009054217bc07181311a3a13a405d8ea519be235c87240f1801203c425082cf1852002416780f5007a324a07ac23b001203c423a848b093e03d42b382ad059e17bc15084a1004216840fe87f910ce0602167c0f108ea08ec15680e300120a8425082cf0fa20bb6142803d0c0229fc17642cf855a08ec00482a101e211d4245849f01ea159c167803d0fa10b3e01285a11c7e1fe440088670fae328c64d8677270e)) (q (ReplayFast.packedGroup 6 0x424c7f880dd24c602145cd805700aa1ebc88684cb05d2159409940dd9fe2443484980d51056097c0cd8191145200040d0802b091a132c06e856504420c747b680e50146210206ec38f0629035606a8ff1212e15fc01590931426001c31280dc81ab443424691251e76403c0159093000a03540769145010a02245cd8a3d021a05b43348779051504362228b8f1afa0e440db8cf481db425c2c6910d08ea403c0b88fef01da11145c78d7d021a31ec1c7838481db0e840b640d5a12e16042c6910d091a11d48928f3b201e00ac2d49093000a03546e480ed02de479c0b687a1114105be0b88761088a2e3c0648d7d021903b66e481710ec204d48cc81e5179e0a14389801d01d904360db80a681bb0e7c1d090ab17522f3a064cb9f18f61dfc2b040a79bfe369c3f78eda8117038c20a810c80e3004c237404f9b26088c7504005819600144158c55009e342c1258ca0809f47044158005019601c4045804f18aa19a48928273171e1a9471e404f800a20ac62a91c11056001406580711e76013c01590970afe451c892910d08ea163406e816f014e0b4c204840705de444415a81c1043a1a944d880c882df06ec053cd0f199230dc62a80210bc2341a045c071212e15fc8a38581221a20ac265808b07aa029c0b784350ade2e6c58d855903760ae4052924482df022c03890970afe443426583d5014e00448a38581224a00ac79d86eb1eda07ac8e585711f6e076a06ec04f000a3402038c04f000a01c424e85791a0101c6027800500e23402065c29b216901c6002882b18aa15e4252882b08ea00148e08071009e0a6c04a80c9848209a2038c005182e470400280710af211d425284b3186e343c064867708aa21bc3ec89bc80e30014683404f897a1234231400580e2470400283b3076a15fc00583d5097a032c778910d0af2013c9198cf2819747044158071000a44342bc8f8f07f60ecc2bf83b500160f5425e8d030986451c00685810b1a3bc40658d291bfa48cc20484071bf605bc28a822d1c0a272439e8f3516420a146e3838d0501032e8e0882b00e2001488685791f1e0fec1d9857f076a002c1ea84bd0986451c0068ef1032a355c0b98ed32216103406e8d71019503766ab80dd03323b6a0cac005221a15e47c783fb076615fc1da800b07aa12f49198c1102e633a20b7c5670197244c0ca40059056470400280cb003a3792065c0cb093a20ac0028c508197123413d800502de425c2bf91470b1a1294038882b019648cc88582a70541032e00280711056032c00e8dda819709ec84b848d000a05bc2c6847500e220ac1de82d307f6032c62542a18cba35942f08de882df20ac00e8ddc800b123418d82db04f600ac14d90970afe47040388475091a129424e914705420b4c204840705de444415a81bb0382087441586a51362001c14283fb24661634180816f187229043fc8f3d100a21341f48ed91ce239040028e2082df0c0416d827b0536425c2bf91c100e211d424684a5093a451c15082d30812101c17781bb07f648cc2c683bd02de032c6164301a38201c423a848d094a127414d827b212e15fc8a382a105b60b4c204840705de06ec684816f18650bbe8a383a303aa15bc697416f8042032433b802b0382444410e8285010610d443b88c50ff21b8c433816e85d30e7c0ea42db893a47040388475091a129414d82a124660b6c3b082ef055a48cc61c8cf1003a0ba472e42ef9a1219dc66282a98552236c45c880310ee30ca16dccfd05b630e476b8eab05d30084154925285b71cf46748c311986008417442a199e633ec4158cf5054230ba153cf6d1f664512150cd7d062d09ee24e84a500e220ac8e082a104f633d4607801d1cf2376c39e801d0f62360a13dc2a11056129477a829b093a11d403891c124660b4c1fd82db04f60a9c61c80c902f60bbc19982ab18ad0bbe00e8e70854f007423a83bd0b2e1cf40658dd90f62360213dc82b077a262413d8d25019634c213dc01d105635344c483bd019609ec15340cb8e7a19dc30184ed07d2216442688a310d621e444c84ad08ae114c294852b0c361b1406581dd09750b6e6098c511f121fe4426929719d506666d28dfd03323b7a169c08b06c109ee13d8316854f345c9198d1484f70cb48278c0f08023032038c27b05360a9c0388813171d01c61538071083a027e0f8809e854f09ec20e846480e309ec038849d040b007464e41db8ef22022038d0970b1a0a9c13d829b094a11d441591c1003a01c46f08d891d120c5c064873d0cee2fa400388b3012a219c95f4071803a00ac153827b0536127425284752382193c10282d300e22cf47f78a9d1946308444e8317050a08ec003926f03b50b4e00e91c116e50816415820480e310740718071129e108c2168b151f4a2ce2153c27b0543123418d41998556066214dc5a50b86216c130800b099a481213dc3b500160ecc2bf83d5097a20ac778910d1dea42d42bc91c1189e0a8414d827a85430a84125905e853720ac2bc90b5076a002c1d9857f07aa12f462784c3228e3e3c006858d1de2443477a91c105360a8600e8e7c85370fec3278c111a060aac22e882f19d21cd439f840d081e35c40ca8cc284f733fc3278c1119fa340c1558b7884e747047728ee104e611d424684a51dba0c5c6d4427387660ed42bc857f0016489476e42699a02) (q (ReplayFast.packedGroup 6 0x4cc1a8405781661c84086805900ba030c142808306a2015c5d68a5f1235015e3908285021a01740f880830166030c1a8806101c617e401e8365239207541918056816707c40618721021a017402c828506861e8c00183ab22d209dc05981c904da2eb48e4803d01c6287450f8617194102ce0598f6d03da08d2086c0c30e420a140f880e3051211247cf81f910c61ccc16c8bd9180e2a92061c10d018a04340f880c2821b0a1409485d304be1c840f8833f030a02f402c8a0901620d34041810d09ce3fc43d491690fce1a042aa86e0821b07c4142803d0e420d34094833f0ba6097c0c280b1017a0164504808301c604c44ff84e906c2123c284804b0836011c26284c307322d2c1b7879f021a058474141319fe21ea426586810d7504a61a680b10262038c7f6806b025104c6058834d007a0e8464f80e3026227ac35b413386860cfc07185f9154a04a601e81871cb1048e20e804e821b27a42ec8af081e31cf4275852881db168c1304041891612f41e384f91782161c8a3920700823d6463b40e58d72337461c40df803a323a011c02505ad00860118021188d032e2c2858104c1029e2228cf6813f19bc130403b814e027c331803b075a070c84c80530012169413090bd0b822282053c09f0cc600ec1d681c521320d8433085a5076e003472a80cb01ba106a04fc5a50766027c26b803b088a2fd404f85e7088a04c41b085a5076e003400580a707aa4d5c06ec7070dea03c2053d103013f027c01dc5a5076e003441590930e1a098483685bf007638c48e08251088a029c06a82bb261a15b43b140d5a12616941db870d04c216fc01d858520da38c4006827f1056339a053c03b0e1a4704128931c80771c3405387590075032615f801d02f100ee2d283b310560edc7d3909300760afc00e81790926417a01dc5a50e1a0984331866f01c641b41db800d1056424c01d82bb1dfe4c3201dc5a50e1a0984331866f076e003c14b85c320da0064006882b1f4e424c00e8df1187e32846108c031946316c64a8c8d18ea060c01d40b5987e328c9a18c8c814f16941db800b014e170c6df920505e60982053d1c10b4a0edc00683b31056424c06480a704c23d542c380c90b4a0ecc1db800d014e09842e0825120da035405a879d053a1c9c0ac84d90b0a20ac8498df103620a4406e8009084103762d283b3076e003406480a7212609842e0825120da035405a879d053a05642c287270362003c14b853709b217e41a8801d211a285491c905f038611ca05ac5a5076e0034130858507ee3fbc4159093088a0d840c5933108360c9c13f808f003a0a4410180dd13fa154c48280b513f103764b0861e81ab078c1268444814f1e642a080a7015e1c8c1fb40c98b4a0ecc0c08f4b05c9029e74b84d726b1027e41585a51e7d022e91e8b8880ab013c85a800523820ed40a783b303f6003c2c1846f08e219a45c784d1049a015404586991ba610bc59d408b928e10bc58e40559ba610bc59e404f809e015424e848d000a18dc84684190396022c0b48fb50cd2072c286877d039e001484f80531141022e00280550c6e1064209805f0b0a1604306808b011b1f54130408b8cd20152043c2fb000d015602a8465002e027a02ac465171d013e2328150802f424c00b882b1626048a015c0052126005c02a8b131056074c043802b0b523cec892910d08ea1234027808b00ee3e64041802b09ce3c941fc408b81c64d7c783408780aa005c58980e3212620ac0e98e3d010600141138361010e3e645a38338810f425c2c08fb70605013e0278e9880ab426400bc01700aa0394975802b0b5202c40719093000a44342658aa5003a0efa02ad12500aa00ac2d480871c462a746724087810e2bb4102408780aa00ac2d480170162403c849807f00ea058c00e80871486057c7ab8f13200235f473a848d1305021e00b802b0b5201fc058801d00aa058c0719093212e0e8c2bf862500af001c7838ca080ab00ac2d480170162020c849805701ca0d447f88f91212e449405c857f0116021c02a86250489022e03a8f231ed9021e1ac820480af00ac2d4801701c6001402b9097224a16047db8def153a1c4c10240578056005c5218055000a005c20a802b0b5202c407180870c0e015c03f801d1e0e39da02bc005002e00ac2d480b1212e424c2bf80570a86022a043c02b0b52005c058900f212605446be4057836e146400381e7011901560f88fef1656067200bc82b221a129424684750056015404380851fde043484980d504be449406e8005212e15fc2c685810b06015c0c8819b056a0e245148451002e163c09484e70d9a037c85f8445171e40043898cf480af3fbc11d82b91c1e015c10b8ecf05ca0d845cf8ebc80af05c42228b8f01921c4c0534055821a424c06a912501ba015c02c80550f5e03b40b680891fde23cc099814882db0e7c15c4133a24a016c02b848d0a16129423a909301aa037411d802b0b5202240b88fef0e26361c7428e811bbe39ec2c887ee821b424c06a912501ba0014086805700aa1ebc0998565068e3022099d10d00aa016c02c80570022424c12f802b0b521234252850b212e15fc11c82c1210e2e8c2228b8f153a2ca464c8df711e601e428c410d8056001404280871e4a443424684c90eee2ea2076c2e10aca1fa2072c4d72219037641580d50056) (ReplayFast.packedGroup 6 0x166861870d0196017401d805901ce05d42d0801d0c8e30fc6508c93194632447bd873f0ffa226c30e85990c0a325c9ca8c7481cf0164386805d00122f5c00e803b0cc2430c06581110b6e032425a8919187e324c64e8bb718410166386805d00122f5c331866101c6430c06580590b4604440e883310e8e34dc0648e0f0111016600e90c300b2246485f83610ace039a02cc05d0cc201bc0ac8009003a430c386841d0ba60cd41b09187042a057414480e70a2629b453489f300b24cda073c76101cd05760718d2a82b3017433080e321861c3406585670ade1afc0ac8b85230a02220acc76105120074073c0e714dd02ce059939480ab107402a415580120f22094c01f0251053e0128a02807315fc01c4149838e1b9a0a3c4d90d5d04fe142830a8267038c6f74131871e10a2096c1f1196d04a614c82f08233168c28340638c12018a081cf8b126103a655280e881a30e040ee85250c2e093c3b590ae809f1ea400ac01b1fa9001600a801d193200ec0024015883a013c85a8005a38220ac002801d002a323c64f86e51945005613281d31461003e2919210800b0074002803b216a013c64c4005800a470400a800f093a136c1ef8f6f099a4dcc00e8ad1158e2b2c4c0879102323e64498842d23b22f4c081888515861f2c11480b71546023c048833708322a145098b310889003e8e08015000a0ecc1da8583001e1e8c84d895108de053c15183c4802b470400284d709a242d41ef80d10ace0052068c4d709a20ed400783b30b0611bc8e08f3b040e2b12062c17f1391030e64c86690186002450d40c38c8e1d04173921d151902d601e883c81670ad428e40a18cc2051a017c285003a00b40178027001e003400580b3018602d415f82bb0296152406885af01420314956812881a3009c01680b3057e02d4068800904b2030c12880cb003a15240069355230e353c092412999261f4461f412588860a7a068c0b3016a030c065802f003a009c01682bf0a92052c007800d001617e40798bd7071e0e849aa831312fa04241bc92ad1f3618e409f806f15f640f4204846109d632340688c9a818b08ec63f83511e820e0c1d08323116e0a7489a82d1018902d6059802d004e0afc15d800d0e161be405a930d053a182c9aa40b5805e007401380b3005a0afc2a4814b05761b8c0618285003209bc49e8343255a464405a40c3822202ce01680b30186020c06d801d2132033e5c784451931030e84c929125de02cc11d8285021211d400e802d005e12845768f5a8167009c01682bb001e002c05981d3047e2d3c8529099013608945eb81ef018502ce059802f003a00b40678ca7050a009c00c800f191e300c5708ad7187e07f43fc884d024a25f475f86870612328c2e583fb08022b3c37281b5252e39ba092c0cf003a00bc56b81250cda0caa092c01d019e00bc570841d191e02cc013802d0576099c15f833901fa4a441c1909904f102ce067801d005a00bc0138ad7024a4c5c0594125801a002c0528b1107a904363298ae0819f009c0168f55004e00b415d82bf050a0074017800f0016033c2fc815d17ae191c070897d21ae42941378f7d143e481408683d91e2a159c17a40cf803a1c0450f810d019e41ec78a410d803a069478a41018c16183c2a040db80120992062c22f0e521182061c97d18f102ce26a87ea814300b4013931681371e8c6b5932d0d460d8c234407f8492333403f8de312ba39a203fc07f12ba21dc73082af1a8501fe68f8dd91bae215480c4077903220dc0aa405d9fe20124222405984a6220a02bc33f05c5014637992f48093006c8cd402b8ef22f2a00dc0570056014415981f1056e0eac3bc90d11fe204947d9807d269e01dc024801b11e216042c1808306a20d843bc84e700b24a2c5d08101051e09d47e340598106139c71c84bd07ee4d5a024c0570056014415b8ff1024a3ecc1b081f107561dd403f807d269e0acc595808323f609743e98685202e27fc273804917ee14646348cc480a300ac02b81f10592031421a80e3105634ec7cf81b30132014400e8ded15ae040412240578056015c80388110161015e01590c31056015c02e81f100560b243d48ff1017a026c062843521860f4c615857f0b0a1d341068a790035015e0f8802b059202f404d80c5086a3e7c69d90c31056007456b810107a20f4c2b38621097a001c2658f6508b20d5451340519656038c1a680b1116a3c8480686831d3e0e844e8402b80a23fc40158aca80a3014402b83a101662b3c2ec811280af475402880e3142600742ee8ded193d01460718acc8057020c4c0802b159e07840718335003a036c566402b80564d3c1c1893d06864754595808301c6015c4c6898f12b225fc2158bbd0a4a0774028405783c2015c05088830fbe016406182a5143e2e7455840c3938a2e744d5405994222e74550405793aa2afc1188af68057015c01591d50686000c4f7402b8056038c9648251212227ac7f6402b80ae00ac19a80c300b20cfc12f821502cd016600e80588187038c061402b80ae038c7f887a9016600ac061c23b125a044a059c0e304a227ac09686b680c31c7c526402b805634ec7cf8a130f523fc40f8833f0036097c3668a7b16a500ae9758057005627cc12f904f00bb007456b40598106038c4fc896313fa27ec0f080da80af020c06180b300ae)))) (q (q (ReplayFast.packedGroup 6 0xe4058410b83e2013c071801b0092143c80982c8820b2bfc4c041019b1a2b1207fc08302b502060408d0a81eb005c02789f481cf005c56b40e58c523eba050c1090141028e6b087d11afd00860108d62807300e400d80a3233600e60518ff10e0200e4222802b01c900e6073803901cb086c2e280fe818b03d42e280c501ca03b431980f8818b002400e80f5018a1e6c08290650b4a040433541058012007407a85c5018a038c2f48ec712e21f5431c8d9d0202326400583b90c6e0512080c00912aa0f6207fd1c101c103e676384aa81eb03d438680c50f3619ac31a82610b4a007431980e509fa2a742a480c50f3619ac07186330c6a039454e8f6119320f640a284e105fd03d6062879b0cd618cc31a80e5153a4b0407040e5a5ea03b2062c0c5007603840728036818b038c7f780c5011203147f780e30206007460140c5818a002483285a71eaa171410d936500123fbc330879b01c62e6c931823721ae1dec0728f7d01ea266c9c1876102a60a4a07ac2dd217e03fc1498e2281cb03141c8802a818b19846d040c38212007461040b39fde45da050ca2101ea30e204fc55d1939027639a80e480b30afc02c407180022602033c4bd00e2481a026c7a71ec2054411340359c220552015c00901e600d47f8802a806b002407980351fe2027a01ac0cb00b2337c15c8ff10642006402680350506198c3308e8f01f100ae04f8059057e0024026809f00b2038c3d383ab227a070c0e28b9b142a435c2bf9239057200d401583d501661da201ac09f00b2337c15f809d0012027c02c804d01420cd415f80671c2202a4071803501860dd47e78ace81432f9400c800917ae424404f804d066a174c0508475015200d40618acf0f4e0eac89e81d7038630bc67d8c4d19f23304864817d11b219cc15440a9a73a0542050d39d009a00240718949006a13a204fc70d009a027c2d3800917ae418c444409f84b617040658619001a002483c86230b4e016433182bd013e0a0c1b6805307560b1c1a8404d8c721c3490e8663009a169c83692dc809b4874331841d00721c3431c801900b2002415f82b904ce09bc029913d25ba41b40508351159e09e4192829d1fee02a402683bd15964d2c19e40a9a1261b5a050c059057e337c04ec0e3004e439201cc10500330164143800917ae02841b0803b0cc2032c3cd8fef050a038c323803926ca1b043b08535270611d425080c5057e337c15c85a124c62e6c0978085248a1dec00c809d01523eb4189801d0202378c6eb81771bb1040610087f9104e25746bf8e4b112a39aa062c6190b9e41e4006809d268d00e6143800917ae028401d801d007102860c484fc80b3430c0628101003a016464c913d01c63244650808900aa29bc050873f1945040600e805909fa470401c40c5850a0a2448c80c5096a48741428036818b246408080ca80730284062879b0ebe1c0c07687270012168c83680cb05ee41e43cd8fef01c6014c96e83ab06a249140e182b90ece00e2062c79b0b461c0c3a5809e8143041406280a1057e0a2452440c58f36168c38180c481431e6c2d18703014203163a6809e814313c486182bd02161984062877d014103167f7855702320312085c619001a1c0c8ad912b031228e43438e0a820b002409c41038206272207dc01b1f31028e380821b1eca17042df82de810332841258c5480f32dd4025402780f2020405184e503461c1400b802700f2028c08d88f7158901e600d80bb00f210e425280810146235c79c84e7088a1c345c140818342020407d8049017503ee0888105016203ea082c08101462c1207ec0450cd10206013810b0342020403c819701463ce449e83ab09d21ddc21c84c8806b00d464c40a7a5de0e3c0f2834b075244ec773800101062e3c55280a681ef116456240a38296041407b80fd028607940c681d50106028c00e800105c60492082c14b03ca0e92073cb8f044d022e073808b23a1039e415808b01c62c6c479810c81ab038c41c408b80121262035c5a72186043a02ec0b7229e0f8a01bc70d00b200dc02e825124821c3401b85f906960354035870d00b200dc02e82510bf208ec86180cb0742022c2de8127007a363454f871b039a30fa045c70d006e17e419f805907420354035803d00ba094411d8e932186032c350878705221d3c09f826b090609c4300808b01ce3c6c8ce827c81cf0b5408481050c56206c0a3840281171c3401b85f9067e01641d0839f00ba09449648e9301961afc78d83670212041414e827f0dee461c265844280d71c3402c803700ba09442fc834b067e076202ec9eb00d500de02c870d001200dc1eb8758806f007401d8c932186191c00e803700b200ec02e80251946007410282fd108a226c75c8ca080bb00742a48c3f1926328c47e8c20806f016438680cb00ba0564135815d21860164071803b003a022c073870d019601740ac826b0cc201bc2d0899706be057c350874f0a92159c17680330912462401b81352041057e40a8a7f1b1a377c30f81cc81cf1e1c53f8e648117016438680cb007601740ac826b003a038c861815d132e0d7c0738dd71c961e1c7358e69047a19e440a808b1afd039e00e8647218600946508ca301ce15f20aec2d102b900960128c3e82bb0e7c3844159a1861c82073c57b13450176861872121861c3406584b50621) (q (ReplayFast.packedGroup 6 0x2e340e2929b0706020c07685b106c20fec01a82dd09ce13a4543847525a2007415a828500fd020e8e885c50f4e1b54351932d0bd221d43478c81013d01ce84c8227008710740548042806301f41b04019803a426400d80832132026c03a8637003201cc01880e1039e2c6401d841880e7014c04d40198136426403a86370f4e006411280532536070c0398329053a1cdc1f540739efa01ca04dc01d2132006a039d32d09cd00d601a9099003a006c029807509ce18dc04d4035a1321b7c7be8bd101ae007400d87a7006a4a6c0878d40806b1e9c90e8075006a01ca053c00501c102962ec8793014a22c44638fc2814b1f3c3f280b7037a04f2051c627003a0b32050cb830dba23ec2b389c902f6338202ac05515c10146028849b0e0a4d32028c0510d5a1a9c31f8705003a426407740518d4e1ab483180f900a1027623a809c813f17140a0409583be04da047c5f90455021e00e8a0681030064056405f814e04c2026c59b1f120b3c46f4029814a3572013cae3085e038a011cff1037d008627a9051092e16242608b23175e017c0c78f59086d003e011814f0041000600e804d004e03f400b800f032200040478ad70c6a0b141e58074800319a40008ad7035a01d2013c00f034e005c00d802700521c1426b81008053003c0d380270036005c0408d8d158a132c000804d0742042c05f838f017200a40a9811924161c82040c00f009a005c7f78f65011d0136007804d0036069c040917e809b003c0d3819b0102447c0264081871e00da007c01701120adc00e8081194e003c12f80d9038e08ec14280f501d2039c570810d187e413c69a872b012a485c1f281fd06260c9418e84b30ff2209c433808705be0c7c93580b1193a132c28c40879842328c0a4889513b23932040c0d901120adc00e81c7001e08ec14280e9066a174c01c800904b2168400d8c3f03fa1fe43ff88051146020465183d9194203342b380a3193a0d1446e873d1c2a397c10f857b0cea131c2ba811d0f2618b40cf40818012006c902920709960bfa007c01d01120adc61f801701b2003c93a90b900d30224142895d1925003e04482b7010e003c3868068801f003c0438089056e01a61c88a130102027c1568b0a801f033c04380d9002e022415b80f501d20e4403490d70bf2014c079800f09623dcc91c84e722fe107402e8980801f003c0504069a17e04542fc400f8c3e08f4007806922fe261420e805d0bf1033e1c180888037006c06740e58036039208cc01b0841015600d80548207006c08140d980360362088c01b0241043e00d82e48217006c09340bb803602ea082c01b123d00fe00d803e81ff006c16140fb8036252a07ac01b133503a600d8b9a810b006c042408980360222071c01b1269035600d890881a3006c49440c780362512062c01b1261030600d843e817b006c48e4087803600e45cd80bd074202fc83f8087142502fe00d8d4f046502f6382803900fa03a205ccb7b07420e3c0138fef0962116c01485af246226ea014c01b216e00a41a5833f062902c612f80b10e4a1d4c2bb86b30d5615541f740b184be3d941464099820a2b12028c7a1246100c65e8936909cd006601892910132006401c87e30062235c1c8913b2672070476788d31eaa0af449086370c6a18cc44985ab00a2162c2fd8685018e3c3a018c0b1013200e43cd88f30fc6014c00c8fef11a618d431990c7021202e401885ab2462084c342800d10360a540b587570182090a05cc29105120e1c0dc40b1813200e447980530032038c7f788d30c6a18cc86381090dda040c6894099818a234c31b8ecf1f2e0a4c334401981aa02641c892911fe20062043cecf010d0266334811f01323eac149409981321d8417b803911a502660718fef0722022202ec01d21320d0c5678099235601742ef8a1280bb426419a801b12622b3c0498e95016e01743e487df118204ec3748489256a2b1204cc22708662b0a00ac0150889023e56b81ab15c1020e84c81be80fb18dc8e8407b8c6e01de00491d080eb05441b0822680e7089c7f2815080b744ec0fa804c8093159c64c401b803642640f880150092436c0a8404f855601ca024c015044d011e1f883f30b02396a00ac049003a00540f8805b089234ec5a58047009e413c2e5826301fe323a027c0f5008e2b5a00ac37b03e2016c05e808f089234ec5a58f9f002a03ec027841d01060e8400e898100f601f45678a2d13e601d450291bb070e0e4c43f8a2300ee272203ec1f100b6112469d8b4b1f3e02f407d80e3015a02c47908e9f149227dc806829080f70e840f8805b017a02642248d3b16963e7c00a80fb01c62cac50980b11e423a7c806935480b7006c02d40758106260400e80e3143a28b478384251449016e024805b00ea02e47b6807b01f6013c041923a80b74d7c0248015008e013c20e80e31392284c1328acb159a2b4415b80d1149100560238007047607c400d8049002a074c3bb90b7089234ec7cf812d065e35cc1ee857f0b0e0e0c4368210808f07cc07185f9009e020c274810f02162e942c08fd50ef207c4027808301c6011c16492171c723edc9ac4047821e042c5d285a30b023f543bc877526be466c0f880f5009e020c0718361059202fc25884e7008e016c25c8f2500fa26ea023c04f034e150c099851125be011c878892a821f) (ReplayFast.packedGroup 6 0x264061400b83ea3ee2003c0010ace3fc43ce800b09a600042b78007001e3fbc25b839106820d2c00d802910ad002e007800d07220074040800a801b3fbc006810900a20042003c00700a2003c00680b300230934028800d00021e740fa8ac5003a134408881e8800f000400d8007072200148c3802e800f003c1c8834b022e001400389f2801f1e747d1400da672007400680510002002c0408014801b1364000879d001a02bc26b84cb003600140a9802e801b14dc99a400b800a00aa000c01d0001001601e8ca1000a0a140164005800a00f47f782850112300a002c2851fde040a001cfef00be000a000cc9900aa32640218027194200e464c8005002e1c3400680250476008c1ec89cb187e003c0ff880110f6002c03386cb0001002e065802508ea132c90291a10016004400983fb039a11d401885390a5a02141fb878700fd00c673584750ab6328473280f11e2d009e84c8043193100060008026805f000408c402d80020582015c001011d009600092c88043000407d401f800217e200dc001018100660008acc800700041a1834d00063c1a00bc0011d8900360008dec80130074000801a800b00740048f2d0072001461f4009800200b430c809a800b328c6498009000a034c0d180e5050a257423e83d915c2010464d400580120014650800d08fa300c00b8c9b0042325a00bc04f0cf60122006c1f706222572004c005158a120c64e400583ee11d425284a10922324c012800501760a144ae400583ee32842cb83af12ba211c155874f11460be46a24001802e0034002866923823cec004900f003a000403e82931942300c61f8c211946006464e4005800a00dc0154017802e1e8400e80050e1a055c76786670c6e1bbc56b4017802e001400690c300020c445244017801a005c00381bf003a0ddc8278ad6802f19a420e8ecf23ce002400e800113e6005c5168377231e300c5128a05013e328200bc009159e0354334841d16a21e9c43f888520fe01f440c87cb140a021c51280b501fe3c6c511400d91ae27240298981003a0a1400680010c8e005c6508c971806324c7b8801f02ca05dc34e83fb0846024c0758075012a01745064017803a0024650800d192e180c00082850c8e403c61f843b21390016053909900ea0034004800511910036006802f0062005c0048033080248747084033805e005c0aa803b0b8a003431b8009006a40ec6b480330bd2037c0838338806b0034004800480670374271402f80fa005a006c01700fa002401c80350cc600ec386802f00d6096c30c938b0cde00344b684fb003a4b5428080f6805f00d401d803f000200cc0178036807f00fc000803500b2002400b870d17ae032c2028433006e0aec032804b130e0134022839f0971011601a8001006e0aec01f877d0e1a198c00b800900f206bc079403f800200d402c870d0cc6005c2028401086618dc031829d007e0aec032804b261a1404037870909920534273403f806e00d69ce80168063038401d802b844e008e09190b4802f3d2401180010576005c52440238012011c3178023001a082449983f50b0a1cb404691d080470024108858107ea0044853801d201e01d408682c4802f0024142802b0c5e0a1401580170046430c33440238c6e0a14004802b041e005c0708669004601aa015c0010522005c142921d2729008e2e28fd30b4e003406e40178f4e005c0008291050a002478886370352082a00bc2850002002481a804b0c22249400b87a723a23ea4967806b006e2dfa00bcf49050a40d40258731124a4e5419a800900a600d419c87d504a9000600b80010062008c00b8045005500c601f805a804719a40118030807f000400b40238cd215bc00b80012275005e00b80450f4219ac84c8017008a184c1134017803a008c004801701c241942d380df0562095c23a8069187d008e00e801701c2002456b895523a1002601f800900460adc045402381b600fc00080098012008a01fc03f00121f8a026ce390a061eba01fc0770c6e01d40048ecf03260b143d28fab00ae013441582bb057e097c01f856f00da15940ea8b91025501b67a980aa809b007402b8009058a189c0c98fab083a0a4c036804d00f62a540498071016e1f1442f807307fd01c60048fab0f4a3b3c4c0807109a622bc37780a080f70244165881d0f9a02dc123404d8012300c026869319420a143239267113e21246498ad7193a2f3421e8477193501b60c980091f56300c650841d0c8e0344063806d0252324a036c09700f5015e00481931f56107400e805701063284601806d018e02f404fc097053201ee03d8073877a2b5a036c193001200741628ca10c4e10740488a49053201b416589c9103a01cc03840839056020c14880bd1056014c041829112d6064c004882b1f56015c0418291020a0074162841d016e1f1440c80a3042a062a02bc01d0012064c7d5841d180628fc54a80d1252a024c03882b1016e1f243ef805706fa2a4a041c009032620ac3d282c523ce206c041800d076a097c252849d063215bc06485650431020e0058011119501ee3188e911d360b2a039c7cd016d0136004811280331cf4243804c802b426400a807b06c1001684c8019000a01cc00a810f00a62e3494d81c50706038404180350b5a139a01ad09900e60054087801923a2001402980e10b8a))) (q (ReplayFast.packedGroup 2 0x740068980800b00140048003000e2b3c00780112226002a008c00900062b3c00c85d9003a007c64f400f8032007400480030002107456780c5001b4b64052400580120074001800708ea1ae40028f3900c200b4745400b931e11d408486e301320272001c1f50f520eb41a6800b09ae0d3c00e8ca10006) (q (ReplayFast.packedGroup 1 0x2c4c282eb1ece2a248908aa68017001c8898008800f00240018acf0002176400280090006007c0108c9e8003002426c80c50012000c000841d159e) (ReplayFast.packedGroup 0 0x64002800900062b3c0628001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35114 : (runProg 6 (evenMask 217) (s35114,get4 s35114 0) p35114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h88 h90 h96 h100 h102 h108 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35114 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z889 u17 17) u26 26),(R (R Z5208 u26 26) u90 90),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2004,(R (R Z6716 u4 4) u68 68),Z2004,Z2004⟩,⟨(R u49 Z2705 49),Z7275,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨(R Z1074 u81 81),(R (R Z5418 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2146,(R (R Z6786 u4 4) u68 68),Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R Z7561 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z500,Z4765,Z500,Z500⟩,⟨(R (R Z1260 u17 17) u26 26),Z5639,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2338,(R (R (R Z6872 u4 4) u68 68) u118 118),Z2338,Z2338⟩,(R u108 Z3111 108)⟩,⟨⟨Z692,(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),Z692,Z692⟩,⟨Z1520,Z6032,Z1520,Z1520⟩,⟨(R u113 Z2526 113),(R Z7087 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z948,(R (R Z5238 u38 38) u102 102),Z948,Z948⟩,⟨(R u36 Z2036 36),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2777 u38 38),Z7376,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1090,(R (R Z5509 u26 26) u90 90),Z1090,Z1090⟩,⟨(R u108 Z2175 108),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2989 u26 26),(R Z7687 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z4796,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1371,(R (R Z5801 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2360,Z6905,Z2360,Z2360⟩,(R u127 Z3151 127)⟩,⟨⟨Z714,Z5051,Z714,Z714⟩,⟨(R u96 Z1645 96),Z6144,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2551 49),Z7136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z974,Z5324,Z974,Z974⟩,⟨(R Z2080 u102 102),(R (R Z6751 u4 4) u68 68),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2850 127),Z7467,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3860,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1129,(R (R Z5531 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2219 108),(R (R Z6832 u4 4) u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z7756,Z3018,Z3018⟩⟩,⟨⟨Z594,(R (R Z4829 u38 38) u102 102),Z594,Z594⟩,⟨(R u96 Z1426 96),Z5840,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2397,(R Z6948 u88 88),Z2397,Z2397⟩,Z3196⟩,⟨⟨(R u79 Z742 79),(R (R Z5088 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1773 36),(R Z6364 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2622 113),Z7190,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1020 u68 68),(R (R Z5382 u38 38) u102 102),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2115,(R (R Z6768 u4 4) u68 68),Z2115,Z2115⟩,⟨Z2891,(R Z7523 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),Z3884,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,(R (R Z5568 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6852 u4 4) u68 68),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3068,(R Z7828 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),Z4920,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R (R (R Z5975 u4 4) u68 68) u88 88),Z1479,Z1479⟩,⟨(R Z2477 u44 44),(R Z7039 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u15 Z765 15),(R (R Z5161 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z6572,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨Z2669,(R Z7212 u88 88),Z2669,Z2669⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3506,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z909,Z5218,Z909,Z909⟩,⟨Z2010,(R (R Z6721 u4 4) u68 68),Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z7282,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3763,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1078,(R (R Z5424 u26 26) u90 90),Z1078,Z1078⟩,⟨Z2156,(R (R (R Z6791 u4 4) u68 68) u118 118),Z2156,Z2156⟩,⟨(R u113 Z2952 113),(R Z7565 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4770 u26 26) u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5789 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2342,(R (R Z6880 u4 4) u68 68),Z2342,Z2342⟩,Z3115⟩,⟨⟨Z697,(R (R Z4974 u26 26) u90 90),Z697,Z697⟩,⟨Z1534,Z6060,Z1534,Z1534⟩,⟨(R u113 Z2534 113),(R Z7092 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,(R (R Z5279 u38 38) u102 102),Z952,Z952⟩,⟨Z2040,(R (R Z6738 u4 4) u68 68),Z2040,Z2040⟩,⟨(R u63 Z2811 63),(R Z7404 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1094,(R (R Z5515 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2179,(R (R Z6814 u4 4) u68 68),Z2179,Z2179⟩,⟨Z2994,Z7720,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4804 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R (R Z5805 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2369 u38 38),Z6911,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3162 127)⟩,⟨⟨Z718,Z5058,Z718,Z718⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6168,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2575 113),(R Z7156 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3639,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z981,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),Z981,Z981⟩,⟨Z2084,(R (R Z6755 u4 4) u68 68),Z2084,Z2084⟩,⟨Z2860,(R Z7486 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1141,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z1141,Z1141⟩,⟨Z2241,(R (R (R Z6837 u4 4) u68 68) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3035 63),Z7767,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4872 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1430,Z5870,Z1430,Z1430⟩,⟨Z2401,(R Z6956 u88 88),Z2401,Z2401⟩,Z3203⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1791 u33 33),(R (R Z6396 u88 88) u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2633 113),Z7198,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3394⟩⟩,⟨⟨⟨Z249,Z3701,Z249,Z249⟩,⟨Z1025,(R (R Z5386 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2125,(R (R Z6772 u4 4) u68 68),Z2125,Z2125⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7529 u88 88) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z460,Z4734,Z460,Z460⟩,⟨Z1189,(R (R Z5573 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z6857 u4 4) u68 68),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R Z3095 u44 44),Z7839,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4937,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1483,(R (R Z5992 u4 4) u68 68),Z1483,Z1483⟩,⟨(R u108 Z2492 108),Z7049,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5187,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6608,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2684,Z7241,Z2684,Z2684⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u81 81) u90 90),(R (R Z5223 u26 26) u90 90),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2022,(R (R Z6725 u4 4) u68 68),Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z7291,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1082,(R (R Z5430 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u108 Z2166 108),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2958 113),Z7646,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4781,Z512,Z512⟩,⟨(R Z1287 u81 81),(R (R Z5793 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,Z3124⟩,⟨⟨Z705,Z4988,Z705,Z705⟩,⟨(R u96 Z1541 96),Z6100,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u49 Z2543 49),Z7112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u81 81),(R (R Z5283 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2050,(R (R Z6742 u4 4) u68 68),Z2050,Z2050⟩,⟨(R u63 Z2826 63),(R Z7410 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z369,Z3832,Z369,Z369⟩,⟨Z1107,(R (R Z5520 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2187,(R (R Z6818 u4 4) u68 68),Z2187,Z2187⟩,⟨Z3005,Z7729,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1392 u95 95),(R (R Z5809 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2378,Z6916,Z2378,Z2378⟩,(R u127 Z3166 127)⟩,⟨⟨Z722,Z5070,Z722,Z722⟩,⟨Z1758,Z6256,Z1758,Z1758⟩,⟨Z2594,Z7162,Z2594,Z2594⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3656,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z994 u4 4),(R (R Z5335 u26 26) u90 90),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2096,(R (R Z6760 u4 4) u68 68),Z2096,Z2096⟩,⟨Z2872,(R (R Z7499 u88 88) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1167,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z1167,Z1167⟩,⟨(R u108 Z2274 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z7795,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4897,Z618,Z618⟩,⟨(R Z1444 u90 90),(R (R Z5957 u4 4) u68 68),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6981,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3215⟩,⟨⟨(R u79 Z753 79),(R (R Z5110 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6504,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2645,(R Z7202 u88 88),Z2645,Z2645⟩,Z3412⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3716,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1052,Z5393,Z1052,Z1052⟩,⟨(R Z2134 u97 97),(R (R (R Z6777 u4 4) u68 68) u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2912,(R Z7545 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4742 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1198,(R (R Z5580 u26 26) u90 90),Z1198,Z1198⟩,⟨Z2312,(R (R Z6862 u4 4) u68 68),Z2312,Z2312⟩,(R u108 Z3100 108)⟩,⟨⟨Z671,Z4944,Z671,Z671⟩,⟨(R Z1494 u95 95),(R (R Z6008 u4 4) u68 68),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2504,(R Z7054 u88 88),Z2504,Z2504⟩,(R u63 Z3245 63)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5195,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6632,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2694 u100 100),Z7253,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨Z935,(R (R Z5229 u26 26) u90 90),Z935,Z935⟩,⟨Z2028,(R (R Z6730 u4 4) u68 68),Z2028,Z2028⟩,⟨Z2771,Z7349,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1086,(R (R Z5479 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2170,(R (R (R Z6799 u4 4) u68 68) u88 88),Z2170,Z2170⟩,⟨Z2977,(R Z7676 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),Z4786,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z5797 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2352,Z6898,Z2352,Z2352⟩,(R u63 Z3128 63)⟩,⟨⟨Z710,(R (R Z5024 u38 38) u102 102),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z7130,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z969 u81 81),Z5311,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2076,(R (R Z6747 u4 4) u68 68),Z2076,Z2076⟩,⟨(R u127 Z2841 127),Z7441,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z383,Z3849,Z383,Z383⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5526 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2212 u44 44),(R (R (R Z6827 u4 4) u68 68) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3014 u90 90),Z7747,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4821 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1403,(R (R Z5813 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2387,Z6943,Z2387,Z2387⟩,Z3188⟩,⟨⟨(R u15 Z731 15),Z5083,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6320,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2598 49),Z7171,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3666,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1005,(R (R Z5343 u38 38) u102 102),Z1005,Z1005⟩,⟨(R Z2109 u33 33),(R (R Z6764 u4 4) u68 68),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2880,(R Z7519 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5562 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2281 108),(R (R Z6847 u4 4) u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3057 127),Z7816,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4907 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,(R (R Z5963 u4 4) u68 68),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z759 15),(R (R Z5157 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1819 36),Z6548,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2664 36),(R Z7207 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3420⟩⟩,⟨⟨⟨Z281,Z3746,Z281,Z281⟩,⟨Z1064,Z5414,Z1064,Z1064⟩,⟨Z2142,(R (R Z6782 u4 4) u68 68),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R Z7551 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z489,Z4750,Z489,Z489⟩,⟨Z1205,Z5590,Z1205,Z1205⟩,⟨Z2328,(R (R (R Z6867 u4 4) u68 68) u118 118),Z2328,Z2328⟩,(R u108 Z3107 108)⟩,⟨⟨Z688,Z4958,Z688,Z688⟩,⟨(R Z1499 u95 95),(R (R (R Z6024 u4 4) u68 68) u118 118),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2515 49),(R Z7068 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z5204,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R Z1923 u97 97),(R Z6696 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2698 u100 100),Z7262,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z5209,Z902,Z902⟩,⟨Z2006,(R (R (R Z6717 u4 4) u68 68) u88 88),Z2006,Z2006⟩,⟨(R u49 Z2706 49),(R Z7276 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z294,Z3760,Z294,Z294⟩,⟨(R Z1075 u81 81),(R (R Z5419 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2153,(R (R Z6787 u4 4) u68 68),Z2153,Z2153⟩,⟨(R u113 Z2943 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,Z4767,Z503,Z503⟩,⟨Z1273,(R (R Z5673 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2339,(R (R Z6873 u4 4) u68 68),Z2339,Z2339⟩,Z3112⟩,⟨⟨Z693,(R (R Z4971 u26 26) u90 90),Z693,Z693⟩,⟨(R u96 Z1528 96),Z6040,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2527 113),(R Z7088 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z949,(R (R Z5249 u38 38) u102 102),Z949,Z949⟩,⟨(R u36 Z2037 36),(R (R Z6735 u4 4) u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2778 u38 38),Z7387,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1091,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z1091,Z1091⟩,⟨(R u108 Z2176 108),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2990 u26 26),Z7708,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z4797,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1375,(R (R Z5802 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2361,Z6906,Z2361,Z2361⟩,(R u127 Z3152 127)⟩,⟨⟨Z715,Z5053,Z715,Z715⟩,⟨(R u96 Z1648 96),Z6148,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2569 113),Z7142,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z975,Z5325,Z975,Z975⟩,⟨(R Z2081 u100 100),(R (R Z6752 u4 4) u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2852 127),Z7470,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3861,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1130,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z1130,Z1130⟩,⟨(R u108 Z2223 108),(R (R Z6833 u4 4) u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3023 63),Z7758,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4832,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u96 Z1427 96),Z5849,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2398 u102 102),(R Z6949 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3197⟩,⟨⟨(R u79 Z743 79),(R (R Z5093 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1774 36),(R Z6372 u88 88),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2623 113),Z7191,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5383 u38 38) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2116,(R (R Z6769 u4 4) u68 68),Z2116,Z2116⟩,⟨Z2902,(R Z7525 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1185,(R (R Z5569 u26 26) u90 90),Z1185,Z1185⟩,⟨(R u108 Z2291 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3071,Z7829,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),Z4921,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R (R (R Z5976 u4 4) u68 68) u88 88),Z1480,Z1480⟩,⟨Z2478,Z7043,Z2478,Z2478⟩,(R Z3229 u118 118)⟩,⟨⟨(R u15 Z767 15),(R (R Z5162 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),Z6588,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨Z2678,(R (R Z7213 u88 88) u118 118),Z2678,Z2678⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u81 81) u90 90),Z5219,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨Z2013,(R (R Z6722 u4 4) u68 68),Z2013,Z2013⟩,⟨(R u113 Z2739 113),(R Z7288 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3764,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1079,(R (R Z5425 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u108 Z2163 108),(R (R Z6792 u4 4) u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2953 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4775 u38 38) u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5790 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2343,(R (R (R Z6881 u4 4) u68 68) u118 118),Z2343,Z2343⟩,(R u108 Z3116 108)⟩,⟨⟨Z702,(R (R Z4975 u26 26) u90 90),Z702,Z702⟩,⟨Z1535,Z6076,Z1535,Z1535⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7093 u88 88) u118 118),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,(R (R Z5280 u38 38) u102 102),Z953,Z953⟩,⟨(R u36 Z2047 36),(R (R Z6739 u4 4) u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2814 63),(R Z7407 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3829,Z349,Z349⟩,⟨Z1095,(R (R Z5516 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2180,(R (R Z6815 u4 4) u68 68),Z2180,Z2180⟩,⟨Z2997,Z7722,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4810,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1388 u95 95),(R (R Z5806 u38 38) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2373 u38 38),Z6913,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3163 127)⟩,⟨⟨Z719,(R (R Z5059 u26 26) u90 90),Z719,Z719⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6196,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2576 113),Z7157,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z983,(R (R Z5332 u26 26) u90 90),Z983,Z983⟩,⟨Z2086,(R (R Z6756 u4 4) u68 68),Z2086,Z2086⟩,⟨Z2863,(R Z7491 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1153,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z1153,Z1153⟩,⟨(R u108 Z2269 108),(R (R Z6839 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3036 63),(R Z7768 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4873 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1437 96),Z5914,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6957 u88 88) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3209⟩,⟨⟨(R u79 Z748 79),(R (R Z5107 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z6400 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z7199,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3395⟩⟩,⟨⟨⟨Z258,Z3703,Z258,Z258⟩,⟨(R Z1046 u17 17),(R (R Z5387 u38 38) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2130 u97 97),(R (R Z6773 u4 4) u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7530 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z472,Z4735,Z472,Z472⟩,⟨Z1192,(R (R Z5576 u26 26) u90 90),Z1192,Z1192⟩,⟨Z2295,(R (R Z6859 u4 4) u68 68),Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z7841,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4938 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R (R Z5996 u4 4) u68 68),Z1490,Z1490⟩,⟨(R u108 Z2493 108),Z7050,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z788 79),Z5191,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6616,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2686,Z7245,Z2686,Z2686⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u81 81) u90 90),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2024,(R (R Z6727 u4 4) u68 68),Z2024,Z2024⟩,⟨(R Z2750 u118 118),(R Z7292 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1083,(R (R Z5434 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2167,(R (R (R Z6796 u4 4) u68 68) u88 88),Z2167,Z2167⟩,⟨Z2961,Z7651,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z513 15),Z4783,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1341,(R (R Z5794 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2348,(R Z6887 u88 88),Z2348,Z2348⟩,(R u63 Z3125 63)⟩,⟨⟨Z706,(R (R Z5021 u38 38) u102 102),Z706,Z706⟩,⟨(R u96 Z1542 96),Z6104,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2544 49),(R Z7116 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3578,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z965 u81 81),(R (R Z5284 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2064,(R (R Z6744 u4 4) u68 68),Z2064,Z2064⟩,⟨(R u127 Z2834 127),Z7430,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z375 u4 4),Z3842,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1108,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z1108,Z1108⟩,⟨Z2189,(R (R Z6819 u4 4) u68 68),Z2189,Z2189⟩,⟨Z3008,Z7731,Z3008,Z3008⟩⟩,⟨⟨Z562,(R (R Z4818 u26 26) u90 90),Z562,Z562⟩,⟨(R Z1393 u95 95),(R (R Z5810 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2380,(R Z6932 u88 88),Z2380,Z2380⟩,Z3175⟩,⟨⟨Z723,(R (R Z5074 u26 26) u90 90),Z723,Z723⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6264,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2595 49),Z7167,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3660,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z995 u4 4),(R (R Z5336 u26 26) u90 90),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R Z2104 u33 33),(R (R Z6761 u4 4) u68 68),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2874,(R Z7505 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1168,(R (R Z5559 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2275 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3050 127),Z7797,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4900,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1447,(R (R Z5959 u4 4) u68 68),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6989,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3216⟩,⟨⟨(R u79 Z755 79),(R (R Z5111 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6528 u118 118),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2647,(R Z7203 u88 88),Z2647,Z2647⟩,Z3415⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3719,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1053,Z5400,Z1053,Z1053⟩,⟨(R Z2135 u97 97),(R (R Z6778 u4 4) u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2914 49),(R Z7546 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4747,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1201,(R (R Z5581 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2319,(R (R Z6863 u4 4) u68 68),Z2319,Z2319⟩,Z3101⟩,⟨⟨Z676,Z4946,Z676,Z676⟩,⟨(R Z1495 u95 95),(R (R Z6013 u4 4) u68 68),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2510 49),Z7058,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z793 79),(R (R Z5199 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6640,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2695,Z7254,Z2695,Z2695⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3538,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z5231 u26 26) u90 90),Z936,Z936⟩,⟨Z2029,(R (R Z6731 u4 4) u68 68),Z2029,Z2029⟩,⟨(R Z2774 u38 38),Z7356,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1087,Z5500,Z1087,Z1087⟩,⟨Z2171,(R (R (R Z6800 u4 4) u68 68) u88 88),Z2171,Z2171⟩,⟨Z2986,Z7677,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z525 15),Z4787,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1366,(R (R Z5798 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2354,(R Z6899 u118 118),Z2354,Z2354⟩,(R u63 Z3137 63)⟩,⟨⟨Z711,(R (R Z5028 u38 38) u102 102),Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6132,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z7131,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,(R (R Z5313 u26 26) u90 90),Z970,Z970⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6748 u4 4) u68 68),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z7449,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z394,Z3854,Z394,Z394⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5527 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2214 u44 44),(R (R Z6828 u4 4) u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3015 u90 90),(R Z7752 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4822 u26 26) u90 90),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1404,(R (R Z5814 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2393,(R Z6944 u118 118),Z2393,Z2393⟩,Z3189⟩,⟨⟨(R u15 Z732 15),Z5084,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6344 u118 118),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2607 49),(R Z7172 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3342⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1011,Z5351,Z1011,Z1011⟩,⟨Z2110,(R (R (R Z6765 u4 4) u68 68) u88 88),Z2110,Z2110⟩,⟨Z2881,(R (R Z7520 u88 88) u118 118),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5563 u26 26) u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2284 108),(R (R Z6848 u4 4) u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3061 127),Z7819,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z643,(R (R Z4912 u38 38) u102 102),Z643,Z643⟩,⟨Z1470,(R (R Z5964 u4 4) u68 68),Z1470,Z1470⟩,⟨Z2454,(R Z7020 u118 118),Z2454,Z2454⟩,(R Z3225 u118 118)⟩,⟨⟨(R u15 Z760 15),(R (R Z5158 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1821 36),Z6556,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,(R Z7208 u88 88),Z2665,Z2665⟩,Z3432⟩⟩,⟨⟨⟨Z284,Z3747,Z284,Z284⟩,⟨(R Z1070 u81 81),Z5415,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2143,(R (R Z6783 u4 4) u68 68),Z2143,Z2143⟩,⟨(R u49 Z2926 49),(R Z7553 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z492,Z4751,Z492,Z492⟩,⟨(R Z1208 u32 32),(R (R Z5622 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2329,(R (R Z6868 u4 4) u68 68),Z2329,Z2329⟩,Z3108⟩,⟨⟨Z689,Z4962,Z689,Z689⟩,⟨Z1500,(R (R Z6025 u4 4) u68 68),Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z7072,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5205,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z1977,(R (R Z6713 u4 4) u68 68),Z1977,Z1977⟩,⟨(R Z2699 u100 100),Z7266,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z903,(R (R Z5213 u38 38) u102 102),Z903,Z903⟩,⟨Z2007,(R (R Z6719 u4 4) u68 68),Z2007,Z2007⟩,⟨(R u49 Z2707 49),Z7279,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3761,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1076,(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),Z1076,Z1076⟩,⟨Z2154,(R (R Z6789 u4 4) u68 68),Z2154,Z2154⟩,⟨(R u113 Z2946 113),(R Z7563 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z506 u90 90),Z4768,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1274,(R (R Z5675 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2340,(R (R Z6878 u4 4) u68 68),Z2340,Z2340⟩,(R u108 Z3113 108)⟩,⟨⟨Z694,(R (R Z4972 u26 26) u90 90),Z694,Z694⟩,⟨(R u96 Z1529 96),Z6044,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2530 113),(R Z7089 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z950,(R (R Z5277 u38 38) u102 102),Z950,Z950⟩,⟨Z2038,(R (R Z6736 u4 4) u68 68),Z2038,Z2038⟩,⟨(R Z2779 u38 38),(R Z7400 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1092,(R (R Z5513 u26 26) u90 90),Z1092,Z1092⟩,⟨(R u108 Z2177 108),(R (R Z6808 u4 4) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2991 u26 26),Z7714,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),Z4798,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1376,(R (R Z5803 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2364,Z6909,Z2364,Z2364⟩,(R u127 Z3153 127)⟩,⟨⟨Z716,Z5054,Z716,Z716⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6156,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2570 113),Z7152,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z977,(R (R Z5327 u26 26) u90 90),Z977,Z977⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6753 u4 4) u68 68),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2855,(R Z7472 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3863,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1132,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z1132,Z1132⟩,⟨(R u108 Z2224 108),(R (R Z6835 u4 4) u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3024 63),Z7763,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4868 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1428,Z5863,Z1428,Z1428⟩,⟨(R Z2399 u102 102),(R Z6953 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3200⟩,⟨⟨(R u79 Z744 79),(R (R Z5102 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z6380 u88 88),Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z7195,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3686,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z5384 u38 38) u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2121,(R (R Z6770 u4 4) u68 68),Z2121,Z2121⟩,⟨(R Z2906 u118 118),(R Z7527 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1186,(R (R Z5571 u26 26) u90 90),Z1186,Z1186⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R (R Z6854 u4 4) u68 68) u118 118),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3086,(R Z7832 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4923 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R (R Z5984 u4 4) u68 68),Z1481,Z1481⟩,⟨(R Z2479 u44 44),Z7046,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z785 79),(R (R Z5163 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1871,(R Z6596 u118 118),Z1871,Z1871⟩,⟨Z2680,(R Z7214 u88 88),Z2680,Z2680⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u81 81) u90 90),Z5220,(R (R Z912 u81 81) u90 90),(R (R Z912 u81 81) u90 90)⟩,⟨Z2015,(R (R Z6723 u4 4) u68 68),Z2015,Z2015⟩,⟨(R u113 Z2743 113),Z7289,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3765,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1080,(R (R Z5427 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u108 Z2164 108),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2955 113),Z7585,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4776,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5791 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2344,(R (R Z6882 u4 4) u68 68),Z2344,Z2344⟩,(R u108 Z3117 108)⟩,⟨⟨Z703,(R (R Z4976 u26 26) u90 90),Z703,Z703⟩,⟨Z1536,Z6088,Z1536,Z1536⟩,⟨Z2541,(R Z7094 u88 88),Z2541,Z2541⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3561,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R (R Z5281 u38 38) u102 102),Z960,Z960⟩,⟨(R u36 Z2048 36),(R (R Z6740 u4 4) u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2815 63),(R Z7408 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,⟨Z1096,(R (R Z5517 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2181,(R (R (R Z6816 u4 4) u68 68) u118 118),Z2181,Z2181⟩,⟨Z3002,Z7727,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4813 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1389 u95 95),(R (R Z5807 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2375,Z6914,Z2375,Z2375⟩,(R u127 Z3164 127)⟩,⟨⟨Z720,(R (R Z5064 u38 38) u102 102),Z720,Z720⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6204,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2577 113),Z7159,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z985,(R (R Z5333 u26 26) u90 90),Z985,Z985⟩,⟨Z2089,(R (R Z6757 u4 4) u68 68),Z2089,Z2089⟩,⟨Z2870,(R Z7495 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z423 1),Z3873,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1154,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z1154,Z1154⟩,⟨(R u108 Z2271 108),(R (R Z6840 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3037 63),Z7784,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4874 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u96 Z1438 96),Z5938,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6958 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3210⟩,⟨⟨(R u79 Z750 79),(R (R Z5108 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R Z6444 u118 118),Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z7200 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3397⟩⟩,⟨⟨⟨Z261,Z3704,Z261,Z261⟩,⟨(R Z1048 u17 17),(R (R Z5388 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2131 u97 97),(R (R Z6775 u4 4) u68 68),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2910 u88 88),(R Z7536 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4737 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1194,(R (R Z5577 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2300,(R (R Z6860 u4 4) u68 68),Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z7850,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4939,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R (R Z6000 u4 4) u68 68),Z1491,Z1491⟩,⟨(R u108 Z2497 108),(R Z7051 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z789 79),Z5193,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6624 u118 118),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2688,(R Z7246 u118 118),Z2688,Z2688⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5227 u26 26) u90 90),Z917,Z917⟩,⟨Z2025,(R (R Z6728 u4 4) u68 68),Z2025,Z2025⟩,⟨Z2755,(R Z7310 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z317 15),Z3774,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1084,(R (R Z5473 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2168,(R (R (R Z6797 u4 4) u68 68) u88 88),Z2168,Z2168⟩,⟨Z2965,Z7670,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z517 15),Z4784,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1343,(R (R Z5795 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2349,Z6893,Z2349,Z2349⟩,(R u63 Z3126 63)⟩,⟨⟨Z707,(R (R Z5022 u38 38) u102 102),Z707,Z707⟩,⟨Z1546,Z6108,Z1546,Z1546⟩,⟨(R u49 Z2545 49),Z7117,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R Z966 u81 81),Z5289,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2065,(R (R Z6745 u4 4) u68 68),Z2065,Z2065⟩,⟨(R u127 Z2837 127),(R Z7432 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z377,Z3847,Z377,Z377⟩,⟨Z1110,(R (R Z5524 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2203,(R (R Z6822 u4 4) u68 68),Z2203,Z2203⟩,⟨Z3012,Z7744,Z3012,Z3012⟩⟩,⟨⟨Z565,(R (R Z4819 u26 26) u90 90),Z565,Z565⟩,⟨Z1394,(R (R Z5811 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2381,Z6934,Z2381,Z2381⟩,Z3177⟩,⟨⟨(R u15 Z727 15),Z5075,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6288 u118 118),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2596 49),Z7169,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3661,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z998,(R (R Z5337 u26 26) u90 90),Z998,Z998⟩,⟨(R Z2107 u33 33),(R (R (R Z6762 u4 4) u68 68) u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2875,(R (R Z7510 u88 88) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1171,(R (R Z5560 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 Z2278 108),(R (R Z6845 u4 4) u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3051 127),Z7799,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4901,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5960 u4 4) u68 68),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6990 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3219⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5112 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6536,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u36 Z2653 36),(R Z7204 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3417⟩⟩,⟨⟨⟨Z275,Z3722,Z275,Z275⟩,⟨Z1057,Z5408,Z1057,Z1057⟩,⟨Z2136,(R (R (R Z6779 u4 4) u68 68) u88 88),Z2136,Z2136⟩,⟨(R u49 Z2917 49),(R Z7548 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z485 u26 26),Z4748,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1203 u32 32),(R (R Z5583 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2326,(R (R Z6865 u4 4) u68 68),Z2326,Z2326⟩,(R u108 Z3105 108)⟩,⟨⟨Z678,(R (R Z4952 u26 26) u90 90),Z678,Z678⟩,⟨(R Z1496 u95 95),(R (R Z6016 u4 4) u68 68),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2511 49),Z7062,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5200,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6660,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2696 u100 100),(R Z7255 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3542,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u17 17),(R (R Z5232 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2030,(R (R Z6732 u4 4) u68 68),Z2030,Z2030⟩,⟨Z2775,Z7358,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1088,Z5502,Z1088,Z1088⟩,⟨(R u108 Z2173 108),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2987 u26 26),(R Z7683 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4790 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1369,(R (R Z5799 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2355,Z6902,Z2355,Z2355⟩,(R u63 Z3139 63)⟩,⟨⟨Z712,Z5047,Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z7133,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3596,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z971,Z5314,Z971,Z971⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6749 u4 4) u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R Z7451 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3858,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5528 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2217 108),(R (R Z6829 u4 4) u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3016 u90 90),Z7753,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4823 u26 26) u90 90),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1414,(R (R Z5815 u38 38) u102 102),Z1414,Z1414⟩,⟨(R Z2395 u102 102),(R Z6946 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3194⟩,⟨⟨(R u15 Z735 15),Z5085,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z6352 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z7177,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3345⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3670,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5354 u38 38) u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2112,(R (R Z6766 u4 4) u68 68),Z2112,Z2112⟩,⟨Z2883,(R Z7521 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5565 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2287 108),(R (R Z6849 u4 4) u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3062 127),(R Z7821 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4916,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5968 u4 4) u68 68),Z1471,Z1471⟩,⟨(R Z2475 u44 44),(R Z7034 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3226⟩,⟨⟨(R u15 Z762 15),(R (R Z5159 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1824 36),(R Z6564 u118 118),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2666 36),(R Z7209 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3433⟩⟩,⟨⟨⟨Z285,Z3756,Z285,Z285⟩,⟨(R Z1071 u81 81),Z5416,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2144,(R (R Z6784 u4 4) u68 68),Z2144,Z2144⟩,⟨(R u49 Z2929 49),(R Z7554 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z496,Z4752,Z496,Z496⟩,⟨Z1235,(R (R Z5624 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2330,(R (R Z6870 u4 4) u68 68),Z2330,Z2330⟩,(R u108 Z3109 108)⟩,⟨⟨Z690,(R (R Z4966 u26 26) u90 90),Z690,Z690⟩,⟨Z1509,(R (R Z6027 u4 4) u68 68),Z1509,Z1509⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7084 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z887 u17 17),Z5206,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2001,(R (R Z6714 u4 4) u68 68),Z2001,Z2001⟩,⟨Z2700,Z7272,Z2700,Z2700⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,Z5214,Z906,Z906⟩,⟨Z2009,(R (R Z6720 u4 4) u68 68),Z2009,Z2009⟩,⟨(R u49 Z2719 49),(R Z7281 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3762,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1077,(R (R Z5423 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2155,(R (R Z6790 u4 4) u68 68),Z2155,Z2155⟩,⟨(R u113 Z2947 113),(R (R Z7564 u88 88) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z507,Z4769,Z507,Z507⟩,⟨Z1277,(R (R Z5676 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2341,(R (R (R Z6879 u4 4) u68 68) u118 118),Z2341,Z2341⟩,(R u108 Z3114 108)⟩,⟨⟨Z695,(R (R Z4973 u26 26) u90 90),Z695,Z695⟩,⟨(R u96 Z1530 96),(R Z6048 u88 88),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2531 113),(R Z7091 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z951,(R (R Z5278 u38 38) u102 102),Z951,Z951⟩,⟨Z2039,(R (R Z6737 u4 4) u68 68),Z2039,Z2039⟩,⟨Z2806,(R Z7401 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1093,(R (R Z5514 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u108 Z2178 108),(R (R Z6812 u4 4) u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2992,Z7719,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4799 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,(R (R Z5804 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2367,Z6910,Z2367,Z2367⟩,(R u127 Z3154 127)⟩,⟨⟨Z717,Z5057,Z717,Z717⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6164 u118 118),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2571 113),Z7154,(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R (R Z5328 u26 26) u90 90),Z979,Z979⟩,⟨Z2083,(R (R Z6754 u4 4) u68 68),Z2083,Z2083⟩,⟨Z2859,(R Z7484 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1136,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z1136,Z1136⟩,⟨(R u108 Z2225 108),(R (R Z6836 u4 4) u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3025 63),Z7765,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z603,(R (R Z4869 u38 38) u102 102),Z603,Z603⟩,⟨Z1429,Z5867,Z1429,Z1429⟩,⟨(R Z2400 u102 102),(R Z6955 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3201⟩,⟨⟨(R u79 Z746 79),(R (R Z5103 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,(R Z6388 u88 88),Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z7196,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3393⟩⟩,⟨⟨⟨Z247,Z3697,Z247,Z247⟩,⟨Z1023,(R (R Z5385 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2122,(R (R Z6771 u4 4) u68 68),Z2122,Z2122⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7528 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z459,Z4733,Z459,Z459⟩,⟨Z1188,(R (R Z5572 u26 26) u90 90),Z1188,Z1188⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z6855 u4 4) u68 68),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z7837,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4928 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R (R Z5988 u4 4) u68 68),Z1482,Z1482⟩,⟨(R u108 Z2491 108),Z7047,(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z786 79),(R (R Z5164 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,Z6604,Z1885,Z1885⟩,⟨Z2682,(R Z7236 u118 118),Z2682,Z2682⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u81 81),(R (R Z5222 u26 26) u90 90),(R Z913 u81 81),(R Z913 u81 81)⟩,⟨Z2016,(R (R Z6724 u4 4) u68 68),Z2016,Z2016⟩,⟨(R u113 Z2744 113),(R Z7290 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3769,Z300,Z300⟩,⟨Z1081,(R (R Z5428 u26 26) u90 90),Z1081,Z1081⟩,⟨(R u108 Z2165 108),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2956 113),Z7614,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z511 u90 90),Z4780,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5792 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2345,(R (R (R Z6883 u4 4) u68 68) u118 118),Z2345,Z2345⟩,Z3119⟩,⟨⟨Z704,(R (R Z4978 u26 26) u90 90),Z704,Z704⟩,⟨(R u96 Z1540 96),(R Z6096 u118 118),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2542 49),Z7108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z5282 u38 38) u102 102),Z961,Z961⟩,⟨(R u36 Z2049 36),(R (R Z6741 u4 4) u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2824 63),(R (R Z7409 u88 88) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z356,Z3831,Z356,Z356⟩,⟨Z1097,(R (R Z5518 u26 26) u90 90),Z1097,Z1097⟩,⟨Z2182,(R (R Z6817 u4 4) u68 68),Z2182,Z2182⟩,⟨Z3003,(R Z7728 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4814 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1390 u95 95),(R (R Z5808 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,(R Z6915 u118 118),Z2377,Z2377⟩,(R u127 Z3165 127)⟩,⟨⟨Z721,Z5066,Z721,Z721⟩,⟨(R (R Z1737 u33 33) u38 38),Z6220,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2593 u118 118),Z7160,(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3652,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z988,(R (R Z5334 u26 26) u90 90),Z988,Z988⟩,⟨Z2095,(R (R Z6758 u4 4) u68 68),Z2095,Z2095⟩,⟨Z2871,(R Z7497 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1155,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z1155,Z1155⟩,⟨(R u108 Z2272 108),(R (R Z6841 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3045 127),Z7793,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4875 u38 38) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u96 Z1439 96),(R (R Z5956 u4 4) u68 68),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6980 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3213⟩,⟨⟨(R u79 Z751 79),(R (R Z5109 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6456,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2636 113),Z7201,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3399⟩⟩,⟨⟨⟨Z268,Z3706,Z268,Z268⟩,⟨Z1051,(R (R Z5389 u38 38) u102 102),Z1051,Z1051⟩,⟨(R Z2133 u97 97),(R (R Z6776 u4 4) u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7543 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z482 u26 26),Z4738,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1195,(R (R Z5578 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2301,(R (R (R Z6861 u4 4) u68 68) u118 118),Z2301,Z2301⟩,⟨Z3099,(R Z7852 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z669,(R (R Z4943 u38 38) u102 102),Z669,Z669⟩,⟨Z1493,(R (R Z6004 u4 4) u68 68),Z1493,Z1493⟩,⟨(R u108 Z2498 108),Z7052,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5194 u26 26) u90 90),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1911,Z6628,Z1911,Z1911⟩,⟨Z2691,Z7251,Z2691,Z2691⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3527,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z922,(R (R Z5228 u26 26) u90 90),Z922,Z922⟩,⟨Z2027,(R (R (R Z6729 u4 4) u68 68) u118 118),Z2027,Z2027⟩,⟨Z2768,(R Z7314 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1085,(R (R Z5474 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2169,(R (R (R Z6798 u4 4) u68 68) u88 88),Z2169,Z2169⟩,⟨Z2976,(R Z7671 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4785 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1363,(R (R Z5796 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2351,Z6894,Z2351,Z2351⟩,(R u63 Z3127 63)⟩,⟨⟨Z708,(R (R Z5023 u38 38) u102 102),Z708,Z708⟩,⟨(R Z1551 u90 90),(R Z6116 u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2546 49),Z7125,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z967 u81 81),Z5307,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2066,(R (R (R Z6746 u4 4) u68 68) u118 118),Z2066,Z2066⟩,⟨(R u127 Z2840 127),Z7433,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z378 u4 4),Z3848,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1119,(R (R Z5525 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2204,(R (R Z6826 u4 4) u68 68),Z2204,Z2204⟩,⟨(R Z3013 u90 90),Z7745,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4820 u26 26) u90 90),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1402,(R (R Z5812 u38 38) u102 102),Z1402,Z1402⟩,⟨Z2386,Z6935,Z2386,Z2386⟩,Z3183⟩,⟨⟨(R u15 Z729 15),(R (R Z5079 u38 38) u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6296 u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z7170 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1000,(R (R Z5339 u26 26) u90 90),Z1000,Z1000⟩,⟨(R Z2108 u33 33),(R (R Z6763 u4 4) u68 68),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2878,(R Z7518 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1174,(R (R Z5561 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2280 108),(R (R (R Z6846 u4 4) u68 68) u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3056 127),Z7807,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4902,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5961 u4 4) u68 68),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3222⟩,⟨⟨Z758,(R (R Z5114 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1817 u97 97),Z6540,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2658,(R Z7205 u88 88),Z2658,Z2658⟩,Z3418⟩⟩,⟨⟨⟨Z276,Z3739,Z276,Z276⟩,⟨Z1063,Z5411,Z1063,Z1063⟩,⟨Z2141,(R (R Z6781 u4 4) u68 68),Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R (R Z7550 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,Z4749,Z486,Z486⟩,⟨(R Z1204 u32 32),(R (R Z5585 u26 26) u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2327,(R (R Z6866 u4 4) u68 68),Z2327,Z2327⟩,Z3106⟩,⟨⟨Z682,Z4953,Z682,Z682⟩,⟨(R Z1497 u95 95),(R (R Z6020 u4 4) u68 68),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2514 49),Z7067,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3249 127)⟩,⟨⟨Z864,Z5202,Z864,Z864⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6668 u118 118),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2697 u100 100),Z7256,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3543,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u17 17),(R (R Z5234 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z2035 36),(R (R Z6733 u4 4) u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2776 u38 38),Z7361,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1089,Z5503,Z1089,Z1089⟩,⟨(R u108 Z2174 108),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2988 u26 26),(R Z7685 u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4791,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5800 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2358,(R Z6903 u88 88),Z2358,Z2358⟩,(R u63 Z3140 63)⟩,⟨⟨Z713,Z5050,Z713,Z713⟩,⟨(R u96 Z1644 96),Z6140,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2550 49),Z7134,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,(R (R Z5318 u38 38) u102 102),Z972,Z972⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z6750 u4 4) u68 68) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),(R Z7459 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z401 u68 68),Z3859,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5529 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2218 108),(R (R Z6830 u4 4) u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3017 u90 90),Z7755,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4825 u26 26) u90 90),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u96 Z1425 96),(R (R Z5816 u38 38) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2396 u102 102),(R Z6947 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3195⟩,⟨⟨(R u15 Z741 15),Z5087,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),(R Z6360 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2621 113),(R Z7188 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5360,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2113,(R (R Z6767 u4 4) u68 68),Z2113,Z2113⟩,⟨Z2884,(R Z7522 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5566 u26 26) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6850 u4 4) u68 68),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3063 127),Z7822,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4917,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R (R Z5972 u4 4) u68 68),Z1478,Z1478⟩,⟨(R Z2476 u44 44),(R Z7036 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u15 Z763 15),(R (R Z5160 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1830 36),Z6568,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2667 36),(R Z7211 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3434⟩⟩,⟨⟨⟨Z287,Z3758,Z287,Z287⟩,⟨(R Z1072 u81 81),Z5417,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2145,(R (R Z6785 u4 4) u68 68),Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R Z7556 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z498,(R (R Z4754 u26 26) u90 90),Z498,Z498⟩,⟨(R (R Z1259 u17 17) u26 26),Z5628,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2331,(R (R Z6871 u4 4) u68 68),Z2331,Z2331⟩,Z3110⟩,⟨⟨Z691,(R (R Z4967 u26 26) u90 90),Z691,Z691⟩,⟨Z1510,(R (R Z6028 u4 4) u68 68),Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z7085 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5207,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2002,(R (R Z6715 u4 4) u68 68),Z2002,Z2002⟩,⟨(R u49 Z2701 49),Z7274,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35114 ok35114)
