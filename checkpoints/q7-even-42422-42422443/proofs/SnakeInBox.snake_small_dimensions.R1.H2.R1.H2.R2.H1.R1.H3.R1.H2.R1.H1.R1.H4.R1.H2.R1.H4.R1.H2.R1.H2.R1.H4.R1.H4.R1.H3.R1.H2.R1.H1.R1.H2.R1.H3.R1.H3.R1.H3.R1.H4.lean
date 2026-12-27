import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s24352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898686447255592) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 102266795671606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 1098983323579875366) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 882808885621522480) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 117658683621460) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 688204) (lf 16711622839) (lf 16711622839)) (node (lf 6510321745) (lf 945860937725395004) (lf 6510321745) (lf 6510321745)) (node (lf 17249050865) (lf 8117504252211544850506) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 864783491727163420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 9150566962934502342742) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044840) (lf 1044957723861254236) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3277113)) (node (node (lf 8486322024707362447522) (lf 7084387486198430908456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967755) (lf 1004418175020449804) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 8117504218126684389388) (lf 1990771) (lf 1990771)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 1008906383028650038) (lf 2483134469) (lf 2483134469)) (node (lf 11216124835161333628944) (lf 1116992771199762486) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 138003542139091) (lf 122607894986800) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 990906273405468720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940249612301) (lf 6715371526736136437776) (lf 26940249612301) (lf 26940249612301)) (node (lf 67624059232299) (lf 15033172052) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 990899682979577924) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 1269911) (lf 105558753935388) (lf 1269911) (lf 1269911)) (node (lf 15302435010) (lf 1004393985495842824) (lf 15302435010) (lf 15302435010)) (node (lf 8255266859) (lf 6936723444023752441864) (lf 8255266859) (lf 8255266859)) (lf 3260741)) (node (node (lf 26940786647049) (lf 11274977320) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412305) (lf 105015306240036) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 936849882931986468) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 927847087293972544) (lf 13355901063) (lf 13355901063)) (node (lf 2007225) (lf 1116994970223018042) (lf 2007225) (lf 2007225)) (node (lf 51133398294605) (lf 127550328922160) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 8560172056890246201400) (lf 1056863) (lf 1056863))) (node (node (lf 936828446616682632) (lf 9150368766067990708240) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1423172670715281436) (lf 138554572243056) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876069) (lf 1098987168514957382) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 1843361) (lf 138546787221532) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 990896930509520904) (lf 1663051) (lf 1663051)) (node (lf 2072805) (lf 8560226073697495678984) (lf 2072805) (lf 2072805)) (lf 3457359)) (node (node (lf 127554691580040) (lf 9150593959243499175976) (lf 127554691580040) (lf 127554691580040)) (node (lf 1080987069898670224) (lf 114362027737124) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147447) (lf 990883183661023270) (lf 8121147447) (lf 8121147447)) (lf 10939924496))) (node (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 1080969471202000960) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 891817741928415288) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 8560199080687033729084) (lf 2023615) (lf 2023615))) (node (node (lf 1515671) (lf 131951059927056) (lf 1515671) (lf 1515671)) (node (lf 516143) (lf 963883575726997582) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 990906280049344592) (lf 6912794663) (lf 6912794663)) (lf 3195179)) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 828739303625916428) (lf 51132727140427) (lf 51132727140427)) (node (lf 8855513644349823500462) (lf 7305739392490930634764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 12684976269) (lf 11677564974) (lf 12684976269) (lf 12684976269)) (node (lf 133055538421954) (lf 1004403883113906214) (lf 133055538421954) (lf 133055538421954)) (node (lf 8121131065) (lf 8117396148228301717546) (lf 8121131065) (lf 8121131065)) (lf 113260637044764)))) (node (node (node (node (lf 155655) (lf 1134999476013858856) (lf 155655) (lf 155655)) (node (lf 26941189333009) (lf 864791189650931766) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798001593970114710) (lf 860288695306485802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 990895278289027120) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 1008923975214694486) (lf 9731956875) (lf 9731956875)) (node (lf 12953526441) (lf 16107044940) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564942032) (lf 891820491177246788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018081) (lf 9003056064037875679324) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164998020239958028) (lf 1116985074618007580) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 680003) (lf 9150666042126304673878) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 1099005860212703327) (lf 136904835915945) (lf 136904835915945)) (lf 3277117)) (node (node (lf 1384489) (lf 9150422822457658785832) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 1044940126306500620) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 846767993437601828) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 878307492936286266) (lf 2617319431) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 864793388674187322) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855819) (lf 122608700391472) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 1099005860212703280) (lf 16980599029) (lf 16980599029))) (node (node (lf 82209907356971112272592904) (lf 756683907872915472) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665754) (lf 119861129461846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1044942872669577284) (lf 1876131) (lf 1876131)) (lf 3293453)) (node (node (lf 1564823) (lf 622620) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 860285394489851912) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925323) (lf 846751500763267080) (lf 1925323) (lf 1925323)) (lf 3211591)) (node (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418129) (lf 101161445556260) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798484) (lf 990895278289027108) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539325))) (node (node (node (lf 9740061023700435124228) (lf 1080971125838446656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772796967) (lf 9298239979323086733370) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 882810542271004722) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 8117477220718175928376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422740499) (lf 105562780467216) (lf 3422740499) (lf 3422740499)) (node (lf 12953559227) (lf 117653516222540) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 1004417079669555274) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 303139) (lf 136347495596060) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 1098953083654496264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 882782497342259212) (lf 7584211023) (lf 7584211023)) (lf 3162451)) (node (node (lf 1400875) (lf 7084369475098456277038) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 122609640030244) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 7674674288259443916838) (lf 16712130775) (lf 16712130775)) (lf 89619862028304))) (node (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 1080969471202066496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244378) (lf 936849883938816056) (lf 16913244378) (lf 16913244378)) (node (lf 9445859000902036996286) (lf 8560280145480326545468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1515657) (lf 8043708236831480463376) (lf 1515657) (lf 1515657)) (node (lf 1564847) (lf 8265105228598277226574) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 1044957723055947856) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 88859811084653856798556166) (lf 8264925063722461151272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 882782499154460684) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323209296) (lf 8560117989505461846028) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342685)) (node (node (lf 12617859212) (lf 119858445107246) (lf 12617859212) (lf 12617859212)) (node (lf 7852433491) (lf 882796792805621798) (lf 7852433491) (lf 7852433491)) (node (lf 136905775456441) (lf 9002857878166480322602) (lf 136905775456441) (lf 136905775456441)) (lf 138549404860444)))) (node (node (node (node (lf 1335431) (lf 1008901984982138926) (lf 1335431) (lf 1335431)) (node (lf 62125695688721) (lf 12214501430) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967253) (lf 1004410480452206634) (lf 8120967253) (lf 8120967253)) (node (lf 16846315707) (lf 936856480001851440) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 1080987066810892384) (lf 11745222795) (lf 11745222795)) (node (lf 16711622825) (lf 117661569302606) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564843680) (lf 909834883244310596) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 17248821441)) (node (node (lf 221199) (lf 12214255644) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 108864469721158) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 747672307484622856) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440961)) (node (node (lf 57727112241189) (lf 864783493069537320) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 1098955282677751820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 846770192460890148) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 927843788759089210) (lf 4765048839) (lf 4765048839)) (node (lf 16308986035) (lf 12482871354) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 122609103093808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 7453331383668640809016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 82209907429036952849055752) (lf 6715398548333900709904) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 2214830097) (lf 15033171996) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 882780300131205128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 57728185999369) (lf 1080956277062467624) (lf 57728185999369) (lf 57728185999369)) (node (lf 12396716473473078771728) (lf 107758515421220) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980549875) (lf 936859778536783908) (lf 16980549875) (lf 16980549875)) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 1597516) (lf 92918464454791) (lf 92918464454791)) (node (lf 30239992635415) (lf 12885590080) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057741) (lf 909832140035276850) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105567) (lf 8117513249515194957880) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 8855301925681393827856) (lf 5838921751) (lf 5838921751)) (node (lf 1581245) (lf 138546787287116) (lf 1581245) (lf 1581245)) (node (lf 16443580645) (lf 990902975072010314) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 1368227) (lf 1008926169741606940) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 860278797688422412) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 828739301008605196) (lf 16175194343) (lf 16175194343)) (lf 3293523)) (node (node (lf 10994736881380117200906) (lf 837765193840148526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 127556167467044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 7453331373773036159014) (lf 16577781975) (lf 16577781975)) (lf 1134996725959720976))) (node (node (node (lf 13624500363) (lf 119857706909772) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 8855401031261475225664) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1044940129259290680) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 7748542345840383574084) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 8855401004873196158992) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241712) (lf 9150566958536455831630) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 1044950575089516626) (lf 16577781927) (lf 16577781927)) (lf 3244337)) (node (node (lf 127005338443943) (lf 6863008542915004121128) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458639373) (lf 1004411577950584844) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 9002857861673805905932) (lf 16175194345) (lf 16175194345)) (lf 3473761)) (node (node (lf 25841409253391) (lf 138550143057966) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820741) (lf 1004413778718703654) (lf 6241820741) (lf 6241820741)) (node (lf 141303956185273) (lf 846777889042399280) (lf 141303956185273) (lf 141303956185273)) (lf 837761900606865448)))) (node (node (node (node (lf 106663500660870) (lf 12215148598) (lf 106663500660870) (lf 106663500660870)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 1044940128319766570) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 936857579513495600) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892968591) (lf 1135039058432458864) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 136353267253326) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 1004417079266902084) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 1319063) (lf 1008908577555300380) (lf 1319063) (lf 1319063)) (node (lf 11953868503918561476612) (lf 630578720997998600) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1117024664621465768) (lf 936823494652755976) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3547567)) (node (node (lf 31338833174537) (lf 9150449844055423057960) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412365) (lf 105014769303588) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 111055640854564) (lf 16309182643) (lf 16309182643)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (node (lf 16443220147) (lf 136351925076026) (lf 16443220147) (lf 16443220147)) (node (lf 53332555817045) (lf 115455096930352) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549821) (lf 7453367412465659838520) (lf 16980549821) (lf 16980549821))) (node (node (lf 114908697043081) (lf 783705505100316688) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738222026781) (lf 131956428636256) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1004423676470984774) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 6509830161) (lf 5637767196) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 909832137216704520) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974507) (lf 9002839845076273135624) (lf 1974507) (lf 1974507)) (lf 3342667)) (node (node (lf 128104447402121) (lf 1134999473396285480) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353681) (lf 122608834625572) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549861) (lf 828753594659766310) (lf 16980549861) (lf 16980549861)) (lf 756694357259911184))) (node (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995575837) (lf 860290895269298232) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056415) (lf 8117450201319434911804) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 9664364560) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1117010363385823308) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1044957722653294666) (lf 16443547845) (lf 16443547845)) (lf 3309863)) (node (node (lf 1315106069458231330) (lf 1135043453861691420) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1053955576127045770) (lf 765688908842614796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 990868890009862156) (lf 16040943791) (lf 16040943791)) (lf 3277145)) (node (node (lf 12550758539) (lf 7896071250339426730030) (lf 12550758539) (lf 12550758539)) (node (lf 133605361377491) (lf 860280998456541222) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 8560226090190170095654) (lf 66528440393833) (lf 66528440393833)) (lf 105564055535644))) (node (node (node (lf 9887797105876965343236) (lf 981897979403911246) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1405189058262908968) (lf 9150666030031676768320) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827035) (lf 882808887433527356) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 9002956971651933814852) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 8855446040869469945872) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 1008926169741606996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642281) (lf 1098993765584724050) (lf 66528037642281) (lf 66528037642281)) (lf 3277107)) (node (node (lf 127005875364007) (lf 819747496795750440) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 936853735249412108) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175145169) (lf 8117450174931155845132) (lf 16175145169) (lf 16175145169)) (lf 3162467)) (node (node (lf 96218744414351) (lf 8265123225404600696878) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 936849882931986480) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 13087604776))))) (node (node (node (node (node (lf 155653) (lf 1080956280485314600) (lf 155653) (lf 155653)) (node (lf 1071961176664227982) (lf 837769591886659638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 1098969576328912934) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 891816085010481200) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 123156241842260) (lf 3154255887) (lf 3154255887)) (node (lf 12416639145) (lf 14362001484) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095471648) (lf 990895278490615868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 9002956974950468698186) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164998020239958042) (lf 11274616860) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 565315) (lf 8855446079352376918102) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 1098999263142862940) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 102265856147496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 990896930777956364) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 9002956940865608237068) (lf 7852679251) (lf 7852679251)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 1080963977066709046) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 105015977410608) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227422780) (lf 1044949469739221040) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 44533509398541) (lf 7084306408210998558736) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439015923739) (lf 16107044948) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 990899676537126980) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 1269903) (lf 1008911876090232860) (lf 1269903) (lf 1269903)) (node (lf 15302435010) (lf 860280996443275272) (lf 15302435010) (lf 15302435010)) (node (lf 7181262891) (lf 7674593206973476683784) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 97862910623780) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681444) (lf 990893079265738788) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 981890282822516800) (lf 13356032135) (lf 13356032135)) (node (lf 2007229) (lf 1135009369000935482) (lf 2007229) (lf 2007229)) (node (lf 51133398294557) (lf 134153237332016) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 9002893914660080746552) (lf 1007735) (lf 1007735))) (node (node (lf 936836693155233932) (lf 100065222246416) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1423205656265465914) (lf 138555109113976) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852597349) (lf 1099000917913403462) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 12953329809) (lf 963883575726948380) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 1004423672310235144) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573144292) (lf 747674506507878412) (lf 138554573144292) (lf 138554573144292)) (lf 3539279)) (node (node (lf 1044936279962468488) (lf 9298167911833444024360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1080987069898670224) (lf 114355585286180) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 1044926379994775590) (lf 7986667575) (lf 7986667575)) (lf 13087408144))) (node (node (node (lf 10403029131) (lf 16644333688) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 1116998268757835840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553499295962) (lf 1004411580903374904) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958111) (lf 9002920938456868274236) (lf 1958111) (lf 1958111))) (node (node (lf 12416376969) (lf 136349106503696) (lf 12416376969) (lf 12416376969)) (node (lf 1581247) (lf 981897974504915022) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 990906273606893648) (lf 16040927463) (lf 16040927463)) (lf 3244331)) (node (node (lf 30239724216359) (lf 783718699239850024) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 1004403881369075724) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 7453313345080875483148) (lf 1974385) (lf 1974385)) (lf 3473755)) (node (node (lf 1548459) (lf 113261375242286) (lf 1548459) (lf 1548459)) (node (lf 1089990970954113218) (lf 860290894061338662) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121032761) (lf 7231970447087142141994) (lf 8121032761) (lf 8121032761)) (lf 119857706909724)))) (node (node (node (node (lf 155659) (lf 864786796906020910) (lf 155659) (lf 155659)) (node (lf 62125695688745) (lf 8855301946572114755638) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272597) (lf 846770194809847850) (lf 6510272597) (lf 6510272597)) (node (lf 16980599003) (lf 1044938474622779440) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956871) (lf 1008926174237950042) (lf 9731956871) (lf 9731956871)) (node (lf 1581241) (lf 16643981388) (lf 1581241) (lf 1581241)) (node (lf 1013431976714698912) (lf 891820484734795844) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 17249018049)) (node (node (lf 270363) (lf 1134999473395925020) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 9298239994716249522262) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 1099005867393450088) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 26940786663461) (lf 9297996775047603634216) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532684431) (lf 1044912086343999500) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 936839987327189028) (lf 16846332147) (lf 16846332147)) (lf 3506545))) (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357025861650) (lf 8265006138411358617658) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410684874907) (lf 108858027065392) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599005) (lf 7674692309255023198258) (lf 16980599005) (lf 16980599005))) (node (node (lf 82209907429028706310520840) (lf 8264898028930557345808) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 94905178124558541550600218) (lf 123159664394326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 1564815) (lf 13825064988) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 801715506838388744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925291) (lf 936823494652854280) (lf 1925291) (lf 1925291)) (lf 3227975)) (node (node (lf 31339370061833) (lf 136350717116456) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192721) (lf 105015977410596) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250566740) (lf 1044938474622779428) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3359103))) (node (node (node (lf 1188972292462395396) (lf 1116998271643877440) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339772796951) (lf 9298276008120105762874) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555767885) (lf 882803389875388466) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105595) (lf 8117504242315940200504) (lf 2105595) (lf 2105595))) (node (node (lf 3422773267) (lf 864770298393133072) (lf 3422773267) (lf 3422773267)) (node (lf 1548475) (lf 119852807913548) (lf 1548475) (lf 1548475)) (node (lf 7852564517) (lf 945866978798223434) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 319523) (lf 138546787287068) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 105012755988492) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 909804095509135372) (lf 7584210991) (lf 7584210991)) (lf 3195219)) (node (node (lf 32438747488267) (lf 100067235512366) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026216531) (lf 120959097602084) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 8117396146029278461990) (lf 16712130743) (lf 16712130743)) (lf 1008895936393117712))) (node (node (node (lf 13624270987) (lf 113260637044812) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1116998268757901376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16913268957) (lf 945860937456959544) (lf 16913268957) (lf 16913268957)) (node (lf 8658067577) (lf 9003002003250161090620) (lf 8658067577) (lf 8658067577))) (node (node (lf 101165808402568) (lf 963849490866536464) (lf 101165808402568) (lf 101165808402568)) (node (lf 1581121) (lf 8855401038958056620110) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1098992666073096272) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 88859811120682653817520134) (lf 8855220874082240544808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 1004410478438940684) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209264) (lf 9002839847275296391180) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3318163)) (node (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1004410480183771174) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283625) (lf 828760191729549360) (lf 141303956283625) (lf 141303956283625)) (lf 783718705078321192)))) (node (node (node (node (lf 1597575) (lf 1080971124630487086) (lf 1597575) (lf 1597575)) (node (lf 35737416572945) (lf 117659958689846) (lf 35737416572945) (lf 35737416572945)) (node (lf 1549304248956272724) (lf 891817740988891178) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250203) (lf 990899676335603760) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 1117015863829921888) (lf 13892706443) (lf 13892706443)) (node (lf 2039993) (lf 119860592590926) (lf 2039993) (lf 2039993)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 778267) (lf 100061195714588) (lf 778267) (lf 778267)) (node (lf 1613893) (lf 120959097626716) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 74770012209160) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729)) (node (node (lf 31339370061863) (lf 8043645199630836695080) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125265038) (lf 1099000914021089292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 101158828245028) (lf 16577880243) (lf 16577880243)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 1008908582051905594) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 113262180548666) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 114362027737136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050845) (lf 7674692312553558081592) (lf 17249050845) (lf 17249050845))) (node (node (lf 79724190736521) (lf 6862972500923845558288) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150619963546) (lf 131956025983066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 1004417079401119814) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 4362346525) (lf 16107044892) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 1004410478170505224) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 7674674271766769500168) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 89464347826477860678582280) (lf 1116985074618302504) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 132506252353743) (lf 122608700391460) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028069) (lf 1044949469739221028) (lf 139104933028069) (lf 139104933028069)) (lf 3539327))) (node (node (node (lf 11342520455) (lf 13826023502) (lf 11342520455) (lf 11342520455)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555702301) (lf 936853737799548978) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105535) (lf 9002956965054864048184) (lf 2105535) (lf 2105535))) (node (node (lf 1237127) (lf 9150449830861283524624) (lf 1237127) (lf 1237127)) (node (lf 16980123837) (lf 981902372551442508) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 1004423676739420234) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 1400995) (lf 1135026961187029020) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 747674510333100044) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 882782497342357516) (lf 16175194319) (lf 16175194319)) (lf 3342675)) (node (node (lf 12550791339) (lf 105564793733166) (lf 12550791339) (lf 12550791339)) (node (lf 102158438002440724053245970) (lf 127550328922148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 7674692302657953431590) (lf 16577781943) (lf 16577781943)) (lf 92369915805724))) (node (node (node (lf 1155085) (lf 123156241842252) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 8265123235300205346880) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1044936275599810616) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 9150548910053085855760) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 9298140911126400680014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 100616656707719) (lf 7084369471799921393704) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493458500) (lf 909832137485139980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175194321) (lf 7453367388276404027404) (lf 16175194321) (lf 16175194321)) (lf 3490145)) (node (node (lf 61026049810471) (lf 1080959575597350958) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852499029) (lf 936853736994242598) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284712) (lf 882806686598234160) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 864783498371137576)))) (node (node (node (node (lf 872488965) (lf 100066497495094) (lf 872488965) (lf 872488965)) (node (lf 11215908654132681310224) (lf 138550679928886) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51133398278219) (lf 1098983323848310826) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 936859778536783920) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 1135043456478969976) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 138552290541646) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 945863686705791044) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 1319055) (lf 1080966172666970140) (lf 1319055) (lf 1319055)) (node (lf 11953940561512599404548) (lf 105012487553032) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621449384) (lf 1044909887320260616) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3178821)) (node (node (lf 57728185999399) (lf 9298023796645367906344) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434573) (lf 93464864047140) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 114354578391076) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 2007219) (lf 138550948364346) (lf 2007219) (lf 2007219)) (node (lf 53332555817037) (lf 120959097602096) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980353213) (lf 7674728341350577111096) (lf 16980353213) (lf 16980353213))) (node (node (lf 114909770817677) (lf 7895990169053459496976) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723839311931) (lf 136354475212896) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1044943978019749958) (lf 1990819) (lf 1990819)) (lf 3473693)) (node (node (lf 6510092321) (lf 117653516156956) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 1004413776705437704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2072811) (lf 8117414143935113560072) (lf 2072811) (lf 2072811)) (lf 3457357)) (node (node (lf 128105521160329) (lf 8265105207707556298792) (lf 128105521160329) (lf 128105521160329)) (node (lf 131956429430990) (lf 111063492804644) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461982863588) (lf 846767993437683750) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 819744752043212816))) (node (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 136352327729216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 882810542673657912) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 8560172059089269456956) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 117657408552976) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 1135024762163740748) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1098989367538212938) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 10773348921001831055364) (lf 6715398561528040243240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 122604942131212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1044912086343614476) (lf 16040911055) (lf 16040911055)) (lf 3293529)) (node (node (lf 15772115115) (lf 8265006131814288850990) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970954113218) (lf 105014500917286) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122665) (lf 846770192460939306) (lf 70926621122665) (lf 70926621122665)) (lf 1335324))) (node (node (node (lf 9887797112474035109892) (lf 1008919577168183374) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1405189058732695592) (lf 9298239982621621616704) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827031) (lf 891817742196850748) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 8560280149878373056580) (lf 8657969217) (lf 8657969217))) (node (node (lf 119859250946186) (lf 9150666003643397701648) (lf 119859250946186) (lf 119859250946186)) (node (lf 1153027620231151800) (lf 1117012562409111636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 1099000918718709842) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309875)) (node (node (lf 127005338427527) (lf 8264961092519480180776) (lf 127005338427527) (lf 127005338427527)) (node (lf 100949364644900102929465358) (lf 936825694683004940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952529) (lf 9002893890470824935436) (lf 17248952529) (lf 17248952529)) (lf 3178857)) (node (node (lf 131403384971431) (lf 8855446057362144362542) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151175) (lf 990896932522786854) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315186360) (lf 990893079265738800) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 92369916100648))))) (node (node (node (node (node (lf 286725) (lf 1080971124227833896) (lf 286725) (lf 286725)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 1099000915765919782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 909830483788398640) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 131952334995540) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297257) (lf 14630469708) (lf 136901614297257) (lf 136901614297257)) (node (lf 141302345474257) (lf 1044940129527726140) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050817) (lf 9003056057440805912656) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 92364614205468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 9150593984532266614870) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1099000919389798492) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 837761895305265192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 990868890211549196) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 91262686642212) (lf 7852679219) (lf 7852679219)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 1135007172595253302) (lf 4630814725) (lf 4630814725)) (node (lf 32439284424723) (lf 105565599039546) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139083) (lf 107764957872176) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020088513050675216444) (lf 1098992666072973360) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 44533509398537) (lf 92368640737296) (lf 44533509398537) (lf 44533509398537)) (node (lf 67623924949035) (lf 16643981396) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1004423676336767044) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 1564827) (lf 1080969471201902620) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 105012487651336) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 8560036922513145774088) (lf 1958123) (lf 1958123)) (lf 3342661)) (node (node (lf 31338833158153) (lf 119858042454056) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192781) (lf 122607492284452) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936103172250681428) (lf 1044936275599491108) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 1008911880586788928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134153036562610) (lf 8265105217603160948794) (lf 134153036562610) (lf 134153036562610)) (node (lf 68725718605901) (lf 134148203995184) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 8117459206319666413624) (lf 1007727) (lf 1007727))) (node (node (lf 936836693155233928) (lf 9150404794865009737744) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1423205656064114716) (lf 113255335444556) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258181) (lf 936859785985917002) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 15100813457) (lf 981897974504865820) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1044940126038065160) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 76969035464716) (lf 1957999) (lf 1957999)) (lf 3211601)) (node (node (lf 1044936279962468488) (lf 9298275998224501112872) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131956429430928) (lf 115461539381284) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130803) (lf 1098969576328527910) (lf 16712130803) (lf 16712130803)) (lf 89619861962768))) (node (node (node (lf 11476770955) (lf 16644595832) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1135012667535753280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034196186) (lf 909832140437930040) (lf 15034196186) (lf 15034196186)) (node (lf 1958079) (lf 8117504244514963456060) (lf 1958079) (lf 1958079))) (node (node (lf 1319049) (lf 138548129792016) (lf 1319049) (lf 1319049)) (node (lf 1564859) (lf 1117005965339295822) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1004423677142073424) (lf 16577798375) (lf 16577798375)) (lf 3260715)) (node (node (lf 88858040197222780681601030) (lf 7600842277067709333544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 860290892316508172) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856913489) (lf 7674674273965792755724) (lf 62129856913489) (lf 62129856913489)) (lf 3490139)) (node (node (lf 1400973) (lf 11677630510) (lf 1400973) (lf 1400973)) (node (lf 6241820755) (lf 1004406082137194534) (lf 6241820755) (lf 6241820755)) (node (lf 136905775554793) (lf 7674692304856976687146) (lf 136905775554793) (lf 136905775554793)) (lf 123156241842204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307492130979886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622097) (lf 9298023804341949300790) (lf 35737416622097) (lf 35737416622097)) (node (lf 8120885333) (lf 882810541734133802) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 1098981670956531760) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745239183) (lf 1080983768276009050) (lf 11745239183) (lf 11745239183)) (node (lf 16711688377) (lf 16912449612) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 1004411581708681284) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17248952545)) (node (node (lf 270351) (lf 11677319196) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 12818571300) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 6789032397843495747592) (lf 136904835899561) (lf 136904835899561)) (lf 3375425)) (node (node (lf 31338833174565) (lf 105564391079976) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 1044957718492545036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 1044926379994693668) (lf 16443662547) (lf 16443662547)) (lf 3539313))) (node (node (node (lf 2617368583) (lf 13087752250) (lf 2617368583) (lf 2617368583)) (node (lf 12550856883) (lf 8855301948771138011194) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 122608834625584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598973) (lf 7231970454783723536440) (lf 16980598973) (lf 16980598973))) (node (node (lf 82209907429036952849072140) (lf 8855193839290336739344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010609527555859234970) (lf 131955757547606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1098986069003329604) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 1826959) (lf 688156) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 860288693024784392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 990866690986606600) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 57728186064937) (lf 138549740404776) (lf 57728186064937) (lf 57728186064937)) (node (lf 12396716473473078771788) (lf 103360468844580) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104933028083) (lf 909834881834975268) (lf 139104933028083) (lf 139104933028083)) (lf 3383707))) (node (node (node (lf 1188972292932182020) (lf 1135012670153392192) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 31339772698647) (lf 12885524544) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057749) (lf 1004410480989077554) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 8560226100085774745656) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 7896071233846752313360) (lf 5570453523) (lf 5570453523)) (node (lf 16980091067) (lf 123151745450060) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 352291) (lf 981902372551442460) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 76972189581324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 936825693676011532) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 10994520702000933650442) (lf 7084387489496965791790) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618214931) (lf 120952655151140) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 8560118003799113007142) (lf 16577880279) (lf 16577880279)) (lf 1080953530431176720))) (node (node (node (lf 11476885643) (lf 5637767203) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 1135012667535818816) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 945857083193573432) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 7453376426261984362564) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 8043744265628499492880) (lf 1269787) (lf 1269787)) (node (lf 35738222010417) (lf 9150548944137946316878) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 990907373118521426) (lf 16040911015) (lf 16040911015)) (lf 3457327)) (node (node (lf 100617059377319) (lf 9150368779262130241576) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 891817738975625228) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323012656) (lf 8117414146134136815628) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3375457)) (node (node (lf 26941189349415) (lf 131953073193006) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045651) (lf 891817740720455718) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283577) (lf 846774590507466800) (lf 141303956283577) (lf 141303956283577)) (lf 878297596123529256)))) (node (node (node (node (lf 1335435) (lf 837769597188259894) (lf 1335435) (lf 1335435)) (node (lf 62126769446953) (lf 123157516910646) (lf 62126769446953) (lf 62126769446953)) (node (lf 189122443133012) (lf 936842187357421610) (lf 189122443133012) (lf 189122443133012)) (node (lf 16846250171) (lf 1044942872669356080) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 1135030262339436640) (lf 11745222791) (lf 11745222791)) (node (lf 12953526441) (lf 123159127523406) (lf 12953526441) (lf 12953526441)) (node (lf 876645) (lf 936856487451033668) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 12482723868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 55531042086981) (lf 134153237332063) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992019110461608) (lf 828737101985251336) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506497)) (node (node (lf 26940786663433) (lf 8265006128515753967656) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 105014500835364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 103358119936036) (lf 16846315731) (lf 16846315731)) (lf 3342709))) (node (node (node (lf 10134560903) (lf 1080966176089964602) (lf 10134560903) (lf 10134560903)) (node (lf 1515699) (lf 12482936890) (lf 1515699) (lf 1515699)) (node (lf 9224371956382669815962) (lf 114355585286192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050813) (lf 8117414170323392626744) (lf 17249050813) (lf 17249050813))) (node (node (lf 114908697059469) (lf 7084333429808762830864) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1004418178912763974) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 6509830173) (lf 16643981340) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 891817738707189768) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 8117396129536604045320) (lf 15772246187) (lf 15772246187)) (lf 3244363)) (node (node (lf 101716168335497) (lf 1080956277062533160) (lf 101716168335497) (lf 101716168335497)) (node (lf 123709085573265) (lf 108864469516324) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980582645) (lf 765703199339659302) (lf 16980582645) (lf 16980582645)) (lf 10939367491))) (node (node (node (lf 11342585993) (lf 1597524) (lf 11342585993) (lf 11342585993)) (node (lf 65424633159703) (lf 119859653066816) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 936846585403932722) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 8560280143281303289912) (lf 2056439) (lf 2056439))) (node (node (lf 1499287) (lf 9664299024) (lf 1499287) (lf 1499287)) (node (lf 16980123837) (lf 1008923970718318668) (lf 16980123837) (lf 16980123837)) (node (lf 2007269) (lf 1044946177043005514) (lf 2007269) (lf 2007269)) (lf 3162407)) (node (node (lf 1466531) (lf 1135030259721961500) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 1004393985764278284) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 909804095509233676) (lf 16175194287) (lf 16175194287)) (lf 3178841)) (node (node (lf 11745452171) (lf 864786791067549742) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020455122562727954) (lf 134153237332004) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 8117414160427787976742) (lf 16577650871) (lf 16577650871)) (lf 100066497314844))) (node (node (node (lf 42333143965709) (lf 131952334995532) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023593) (lf 8855446067257749012544) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 1098983324787834936) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 8117504248913009967172) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 9298122862643030704144) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288176160) (lf 1008923970718318676) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266164902) (lf 1044957723190165586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195187)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249052440094493409292) (lf 909804096918732812) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192074449) (lf 7674728317161321299980) (lf 132507192074449) (lf 132507192074449)) (lf 3514795)) (node (node (lf 91277957943850287122169870) (lf 1080959575597416494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433477) (lf 945860936248999974) (lf 7852433477) (lf 7852433477)) (node (lf 9445854497302812360888) (lf 891813885987192880) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 878307491728326696)))) (node (node (node (node (lf 2483101701) (lf 927841589735833654) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333678120) (lf 1116992771199696950) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 104576584825608357357895706) (lf 1098971775352168490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 1044946171204288560) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 26939175837705) (lf 9663905808) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 14362001492) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 945863680263340100) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 1564833) (lf 1116994970222805020) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 74773166325768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 747672308155727880) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 57727112241161) (lf 11274911784) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523155985) (lf 12818186276) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 127550328537124) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 105564055633984) (lf 13355835527) (lf 13355835527)) (node (lf 1548473) (lf 963872580610654266) (lf 1548473) (lf 1548473)) (node (lf 68725987057755) (lf 122610311200816) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 7748515317645549535288) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 720655664502898824) (lf 8264925050528321617936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570860061) (lf 138553498501216) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 1044957722384859206) (lf 1597603) (lf 1597603)) (lf 3490077)) (node (node (lf 1319057) (lf 119852807847964) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 936823495659749384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974501) (lf 8560136001704948105224) (lf 1974501) (lf 1974501)) (lf 3359055)) (node (node (lf 101166412513416) (lf 8265123222106065813544) (lf 101166412513416) (lf 101166412513416)) (node (lf 123159329751184) (lf 111057050353700) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023543) (lf 909818389160394790) (lf 2023543) (lf 2023543)) (lf 837759150552727568))) (node (node (node (lf 5033271307) (lf 15033983072) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 882806688410271800) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 9002893916859104002108) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 119856431841296) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1008926169741606988) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1099000918181838922) (lf 7047274567) (lf 7047274567)) (lf 3424553)) (node (node (lf 10773348921001831055364) (lf 6862972514117985091624) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 6936804511016068513804) (lf 16040911023) (lf 16040911023)) (lf 3342681)) (node (node (lf 102816082649227) (lf 8855301942174068244526) (lf 102816082649227) (lf 102816082649227)) (node (lf 119861130453186) (lf 860285396503117862) (lf 119861130453186) (lf 119861130453186)) (node (lf 8121131113) (lf 936842186350526506) (lf 8121131113) (lf 8121131113)) (lf 1597468))) (node (node (node (lf 9731940491) (lf 1080977171206242382) (lf 9731940491) (lf 9731940491)) (node (lf 12416639145) (lf 9298276011418640646208) (lf 12416639145) (lf 12416639145)) (node (lf 1827023) (lf 909830485197799484) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 9003002007648207601732) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569869) (lf 819747494782369820) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 1135030259721961556) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282160193960349040680) (lf 1044956072647655516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424567)) (node (node (lf 127005875298439) (lf 9150404808059149271080) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929432590) (lf 945860934504169484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419314385) (lf 7674755338759085572108) (lf 141303419314385) (lf 141303419314385)) (lf 3211625)) (node (node (lf 855780147877691534) (lf 9150666020136072118318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164807) (lf 1004423674323501094) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 1044936275599491120) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 92369916166184))))) (node (node (node (node (node (lf 548869) (lf 1116985077504344104) (lf 548869) (lf 548869)) (node (lf 35737416622121) (lf 864791189114060854) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553853078) (lf 93464864096298) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 936852081955274800) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 136350381572180) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 15033172044) (lf 16711622839) (lf 16711622839)) (node (lf 123709890896033) (lf 1098983325056270396) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249018097) (lf 9003002015344788996178) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164998020038606860) (lf 1008898681950502940) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 9298167937122211463254) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 1099005865245966440) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 8486322024707295297670) (lf 8264979106917989695528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 1004423672578670604) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 828753594659684388) (lf 7718199347) (lf 7718199347)) (lf 3457393))) (node (node (node (lf 1105927) (lf 864793393975787578) (lf 1105927) (lf 1105927)) (node (lf 11289920815357227327522) (lf 864793388137316410) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733373595) (lf 107758515421232) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824769596) (lf 1098999263142838320) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 82208726765350394861289480) (lf 756683907336044560) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 94902964506261946789871642) (lf 16912449620) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 1044942878508122180) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 1237135) (lf 1116998268757737500) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 74773166424072) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 828737101985349640) (lf 2056427) (lf 2056427)) (lf 3162439)) (node (node (lf 57728185999397) (lf 123156577386536) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395921) (lf 105015708942372) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087124272316500) (lf 1098979471933243428) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506557))) (node (node (node (lf 1122313) (lf 1080969474624847936) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 9298167921729048674362) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 860288695843356722) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 7674755362948341383224) (lf 1007711) (lf 1007711))) (node (node (lf 936836693155217544) (lf 102264245534736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1423205656265465884) (lf 981897974504865868) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258149) (lf 936859779543466058) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 15101075617) (lf 123151745450012) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 1098983321566609416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 828739301008506892) (lf 7584211051) (lf 7584211051)) (lf 3244369)) (node (node (lf 127555698237576) (lf 6863008546213539004462) (lf 127555698237576) (lf 127555698237576)) (node (lf 1728595) (lf 115455096930340) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 6936777503711955402790) (lf 16712130791) (lf 16712130791)) (lf 927831143100301328))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 7896134310629814681664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 936853738202202168) (lf 138553499295962) (lf 138553499295962)) (node (lf 1827007) (lf 9002956967253887303740) (lf 1827007) (lf 1827007))) (node (node (lf 1515681) (lf 1080943082922934288) (lf 1515681) (lf 1515681)) (node (lf 1564855) (lf 8043744299713359953998) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 1044949469739343952) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 88859811120685952419553314) (lf 783718699776720936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336231399437) (lf 882810539720867852) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 8117396131735627300876) (lf 62129454063665) (lf 62129454063665)) (lf 3539291)) (node (node (lf 1548429) (lf 117659421818926) (lf 1548429) (lf 1548429)) (node (lf 5704933445) (lf 882810541465698342) (lf 5704933445) (lf 5704933445)) (node (lf 136905775554745) (lf 8117414162626811232298) (lf 136905775554745) (lf 136905775554745)) (lf 131952334995484)))) (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (node (lf 62126769446959) (lf 12214435894) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967255) (lf 882798991828877354) (lf 8120967255) (lf 8120967255)) (node (lf 16846315739) (lf 909834881834975280) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892722831) (lf 1135026963804553306) (lf 13892722831) (lf 13892722831)) (node (lf 1515689) (lf 13825114190) (lf 1515689) (lf 1515689)) (node (lf 9445746397716005126304) (lf 909834889686761540) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17248952513)) (node (node (lf 778273) (lf 95663149137948) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 107764958093380) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 8117197971152999383048) (lf 136905372803241) (lf 136905372803241)) (lf 3408193)) (node (node (lf 22542605918217) (lf 864783492532666408) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 1098983321835044876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 93461709930532) (lf 16443662515) (lf 16443662515)) (lf 3178869))) (node (node (node (lf 2617434119) (lf 102265520750650) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 9150449853951027707962) (lf 16308953267) (lf 16308953267)) (node (lf 8191345281055680184474) (lf 111057050353712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050869) (lf 7305757431078695960632) (lf 17249050869) (lf 17249050869))) (node (node (lf 82209907429036952849072136) (lf 9150341744470226436112) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9224227824150620029098) (lf 136353804124246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 909835989198389318) (lf 1892547) (lf 1892547)) (lf 3408145)) (node (node (lf 8191210140627507527822) (lf 14630469660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 882810539452432392) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1044909887320358920) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 57727649128457) (lf 1008898681950797864) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396644407632502292496) (lf 107764957872164) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712114419) (lf 936856480001851428) (lf 16712114419) (lf 16712114419)) (lf 3473791))) (node (node (node (lf 9731907719) (lf 1335372) (lf 9731907719) (lf 9731907719)) (node (lf 65424767508519) (lf 113262583201856) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555767837) (lf 891817741525762098) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 9002947957855609290808) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 136347495596108) (lf 16980091067) (lf 16980091067)) (node (lf 1908965) (lf 990902981514461258) (lf 1908965) (lf 1908965)) (lf 3260709)) (node (node (lf 417827) (lf 1008923970718318620) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 122604942032908) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 747674507178983436) (lf 16175194347) (lf 16175194347)) (lf 3277139)) (node (node (lf 10994736874783047434250) (lf 102266258800686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 122610311200804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 7305757421183091310630) (lf 16577880247) (lf 16577880247)) (lf 1116982327450206224))) (node (node (node (lf 13624369291) (lf 117658683621452) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558569) (lf 8265105220901695832128) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 990896933730746424) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 7674755369545411149892) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 8265105194513416765456) (lf 3959660571) (lf 3959660571)) (node (lf 70922862534705) (lf 9298122896727891165262) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577781959) (lf 1004423677276291154) (lf 16577781959) (lf 16577781959)) (lf 3522863)) (node (node (lf 96218610196615) (lf 9297942731852075089960) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140365) (lf 891789698409218060) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991730552880) (lf 8560136003903971360780) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408225)) (node (node (lf 61026184060971) (lf 136351119769646) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135158341) (lf 909832139229970470) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 936846584397054000) (lf 136905641238713) (lf 136905641238713)) (lf 819747502097350696)))) (node (node (node (node (lf 1597579) (lf 864791194952532022) (lf 1597579) (lf 1597579)) (node (lf 62125695639569) (lf 131953610063926) (lf 62125695639569) (lf 62125695639569)) (node (lf 189124053827670) (lf 945849386612178986) (lf 189124053827670) (lf 189124053827670)) (node (lf 16846119099) (lf 1098986069003108400) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 1117024659922944112) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184553) (lf 131955220676686) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 936856481008582724) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 1319067) (lf 102260219002908) (lf 1319067) (lf 1319067)) (node (lf 11953940565911115702338) (lf 860264503768612872) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1117020816129425576) (lf 846751500763168776) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522881)) (node (node (lf 57727649128487) (lf 8855301938875533361192) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 122606686879780) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 107756703318052) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 1135009371618508858) (lf 11208302727) (lf 11208302727)) (node (lf 1548467) (lf 131953878499386) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 115461539381296) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 7305793459875714990136) (lf 16980549853) (lf 16980549853))) (node (node (lf 114908697059465) (lf 95667175669776) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 990900782491205702) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 4362346513) (lf 16912449564) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 1004411577682149384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980517099) (lf 8560117987306438590472) (lf 16980517099) (lf 16980517099)) (lf 3293515)) (node (node (lf 128105521160359) (lf 1116985074618368040) (lf 128105521160359) (lf 128105521160359)) (node (lf 132505178595473) (lf 108858027065380) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114405) (lf 801731996492890150) (lf 16712114405) (lf 16712114405)) (lf 89619861569552))) (node (node (node (lf 92368641532038) (lf 14362894422) (lf 92368641532038) (lf 92368641532038)) (node (lf 93696104730989123407855654) (lf 123158187999296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556749) (lf 1044940128856637490) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 7748515319844572790844) (lf 2056431) (lf 2056431))) (node (node (lf 1761431) (lf 113259361976336) (lf 1761431) (lf 1761431)) (node (lf 2072765) (lf 1080981565829988428) (lf 2072765) (lf 2072765)) (node (lf 1876165) (lf 1044946171204460618) (lf 1876165) (lf 1876165)) (lf 3211559)) (node (node (lf 1315073083908046852) (lf 1135039055815114780) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 981897982089117834) (lf 860280996711710732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 936825693676109836) (lf 16040943823) (lf 16040943823)) (lf 3211609)) (node (node (lf 15772016811) (lf 864786791604420654) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222074355730) (lf 134148203995172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 8117477210822571278374) (lf 2039929) (lf 2039929)) (lf 102265520603164))) (node (node (node (lf 9887580933094851559428) (lf 138549404860492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11511308769138242404392) (lf 9298167925027583557696) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843423) (lf 882810542942093372) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 8117513256112264724548) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 8265123208911926280208) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268019740704) (lf 1080981565829988436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 1098993770618060882) (lf 1908841) (lf 1908841)) (lf 3227955)) (node (node (lf 100617059360903) (lf 819747496258879528) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 1004413776973873164) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 7748515293456293724172) (lf 17248952553) (lf 17248952553)) (lf 3539297)) (node (node (lf 91277957943850287122137102) (lf 8855401021365870575662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 945847187588923430) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 909828284765110320) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 11275624488)))) (node (node (node (node (lf 4630585349) (lf 981884785264377910) (lf 4630585349) (lf 4630585349)) (node (lf 11216124826914795094032) (lf 7896134305132256542774) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733439179) (lf 105015708942384) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 945870276460675120) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 44531361882121) (lf 6420223621556246741008) (lf 44531361882121) (lf 44531361882121)) (node (lf 33539064487979) (lf 14630469716) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1004418178778546244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1826977) (lf 12885426204) (lf 1826977) (lf 1826977)) (node (lf 97926681115943859833552900) (lf 860278797419986952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 6789149491433807593480) (lf 7449960491) (lf 7449960491)) (lf 3227973)) (node (node (lf 31339370061861) (lf 113260972589096) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192783) (lf 6375735332) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306159701) (lf 882806686598234148) (lf 66528306159701) (lf 66528306159701)) (lf 3375485))) (node (node (node (lf 11208417415) (lf 107215269232704) (lf 11208417415) (lf 11208417415)) (node (lf 16443220153) (lf 7896134307331279798330) (lf 16443220153) (lf 16443220153)) (node (lf 53332555816989) (lf 127556167467056) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 8117450199120411656248) (lf 1056891) (lf 1056891))) (node (node (lf 7674566190327676371080) (lf 8855220860888101011472) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 68723839311901) (lf 136355548954736) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1098987173548294214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 1581217) (lf 123151745384476) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 945830694914506760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2072817) (lf 8117504215927661133832) (lf 2072817) (lf 2072817)) (lf 3408207)) (node (node (lf 127555698237606) (lf 8855446054063609479208) (lf 127555698237606) (lf 127555698237606)) (node (lf 131955422773392) (lf 122609103093796) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147479) (lf 936839987327270950) (lf 8121147479) (lf 8121147479)) (lf 864780748316999696))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 981890277923455040) (lf 135802102669479) (lf 135802102669479)) (node (lf 105181121531399715726983196) (lf 1004410481391730744) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023647) (lf 7674755365147364638780) (lf 2023647) (lf 2023647))) (node (node (lf 1237129) (lf 123154966773776) (lf 1237129) (lf 1237129)) (node (lf 516151) (lf 1135026961187029068) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 945870277333106768) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 1315106069256880132) (lf 7084333443002902364200) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921925) (lf 860288693293219852) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 7231952416195958210572) (lf 16040714415) (lf 16040714415)) (lf 3359067)) (node (node (lf 8633913991695749628042) (lf 9150449847353957941294) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133055269986498) (lf 860288695038050342) (lf 133055269986498) (lf 133055269986498)) (node (lf 66528306077753) (lf 6936777505910978658346) (lf 66528306077753) (lf 66528306077753)) (lf 10939367452))) (node (node (node (lf 9664831626) (lf 1135020366734786638) (lf 9664831626) (lf 9664831626)) (node (lf 1515703) (lf 13825065036) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 936852082962071612) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 9003056050843736145988) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478020867438799962124) (lf 837761893560287260) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1153027620231151776) (lf 8265123247394833252438) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 1044956066809110620) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522871)) (node (node (lf 6715398561535624495238) (lf 9297978760649094119464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 945832893937762316) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731804368) (lf 8117477196528920117260) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309929)) (node (node (lf 1071961176664260774) (lf 7084387493895012302902) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211661586583) (lf 1044940128051331110) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1098979471933243440) (lf 2056315) (lf 2056315)) (lf 981877088682983464))))))
set_option maxRecDepth 524288 in
private def p24352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1a39ac7970e691bc63cb86f08d4f1e5c35347578f3a1d5a3a2c79d0e89127e3cd849e8d271e6c34947498f361d22324c7af0c911de63d986488d8f1ec432446c58f56192224fc779093d045636281148d871b0c08a46c18d8e045234dc6c10229003634d800c8d271a4c00642a785ba0a9a154c2dd05510aae16e82aa86fb11d41be4347860e0d1a1a5c30706950f5618483d49d8711e47614f5385ca3d4a17ec2e305f90c060a383009e9311dc7a44f4782a23d1a795c47b1e553d360a98f4c9e870b947a14eb785163ada12ec4f304b93bc633e8ef09e53148c7944357861e0d5a77bc30f1ded3b5601c8ed49dff0c3c77f4ee9860a3ba2762c2e91d8907fe17481fe840b0ba4102439588fa0e52216c47908590d76187835c86ab0c3c1aa438f88fa0e3a1c6c47d07190e4e23e839284cb0b9c132426985ce09a2135c2e704d50ad617282b4855f0b9415742ad85ca0ab20c2c151030906060a88180830f05440c343e386220f8a1eec31107b905fe0a8817e867b0c3419e440988f61022203c47b080d101623d840484c70b9c131426785ce099a119c1550465077e0a981de867f0c3419f433b861a0cea19bc30d066d0ce6186833886b30c3c1ac435b861e0d6a1f0c31107c1100623d8400880711ec20142fb85c60bea17cc2e305f1123623b848c886b11e421a443188f210c2217c479085d10ce23c8432891711dc245448988ee1222247c477091d3d761868f60897b0a1c7ae43db86220f6a009c4bd00253b2623d8ec89da30b9c7684799818a00ec0c1420182fe061427682008dbb1e6436e46fd8f321bf27b4c13d01893d9e2d38f65863a1c8c3c94f63827e0bfa761c0f71d853d8602184f3067d3d7e04a809100310c76181831c9ebb0b9c2e580d504cd3a6607a8e9887bf0c441ef4f5b85d202347624f5982660ae407781029eaf03dc044812e9eab133c28b46bf8e321afa7a9c60d055d3d4627485168a9f15442a784be9e9f0b9c06a826287bf16641ef4f4d861e14d425f4013895e004c0c24f4b88ee0504341848c85630b941584f4982821232374c70b0dd13d1e01b818487b711e423d83da9e8b13c427686689483074c1574229829e08a24efc21113bd25264a48a41057229aa7a1c60d05613bb63408eec85fb1a1417e4f4186220f7a79fc4dd005613fc0258f3d8efe1a8e3b586a29e77054427481809d6f0b8c09f82d305f91bae75b86ea9e73020c0fb42b385ca0aca79bc2e50c1a0aca101c2e904053cd626284fe9e6707fc2acc55d0ab212fa18cc30306313cc60a6805b03a10c0634883009e5f131418e4e7386de0db41b18e729e5b27bc52d820d11c534366868d27013e3542686c0a3014a3432795c0d708093ca60a6805f03a11c8e3b587229e4f045c09080ea9e4b12ac25686189d3f13cc74f439188ee0ed404783909e470b8c348814705f93c86348814705fd07d62a582e10422020c0fa4f1f811a030a78ec68505fd3c6e33882f29e33050c17f4f178dbe1b2278ac6070cfe19a22f8c30d08fa11ec19f44918d2212422f4c5e90be219a2379c05f039d031e3cd86f28183031c08d80c09e27082c10a88b4892311dc0a38490817f023c05f4f11897e16b42a1425985be0962350c6a10e393c3e00f801b1ae93bc616d8ef09e1b007c18d4f0b861a00f404c833e84bb097474f435780ce0d5a784c7ad0dd53c1e237848302021ae63b787a30d713c1606b80ea9e073adc39e46078c12181c25f4f019b3636fc0c78d2a830705440c14eff80ce0d6274fc1511d3d3bf617183009df704440564ef981e2107275fc47d01323afa77bc06706b53bd6237813b1de2120c779c7150ee71dd43b94ef182760bda777c2e50c2a3bb62a786689dd7051c180415d898e0572774c4e100620cba773c13d01d53b960c78ee382b63b860248edf8d961a863ce86a09dbb02e402b45fd817201fa2fcc5fd0c9a17e276dc1a902b53b6634a871a9daf068c0ad4ed5894e128419d415f829200840af4ed38292057a768c5d501ba099a399c7330f361c6a767c0611d9b039406f812e9d9715dc2b886689d93175406e84049d8f17942f586689d8b15541014ec38c1610c2760c47709213ace187853500e20d6236aceb30da90c8618584d706413afe2af83909d7b0ba41004ebb88fa157c1ca46db88fa0e4234fc69f0db53ae636c872f8ed61cba75bc7ad0f091c9e3cd87328d2b1a543934005800a000426f81689d6300140018eb09d6b1c9c759c79b0ef51cee3c4873a86470c2c19146df8f361b7a3a7c0d7025d1a6634c874e800f001c000877d89ba0cb234bc6970ef93ac614f858504551be634c86f88e531a5c394474d8bba13fa373c7350f2e1d3236bc6d70f3a1bd234ec69d0dcd13663ce86d68647136419144d38616134c19041fd85d207f239bc30b06411a7634e87369d5f1b5c3ce86e09d5b1e6c36a46e38f2e1b8a755c4df09fd3aa63b886b18f121ac2753c0db00313a96069801885ff0b8c17f4ea3810608340574ea1899e15fa74fc04303090bd616d82f480a3014400c4e9d87ca0fc471e4e499d3a38fc1b38e489d3b0da41b88e389d37054400984af030d056e0a4815a9d33194c32581d905653a5674a8e911d2f2a1c1d588d49d2b2a24749cab9074e2382748c3a507362a52747c03b007e04ba746c20f04322302745c13b05e5) (q (ReplayFast.packedGroup 6 0x4ac08e81e517b20a7c2678f2905862fbc30d80670a523bfc2a1807f076e0312835c28f037941a65f182ed17b5419e39b8be68d4f1a9c366506589ba00ac19750638ca619842fd506189ba3cd2184c587019a0c2282fc6530cc217da82eced30b4e416e3c186cea0b3068c5ed50578b1a0f8282ac2e705d2414e01b817ea01f152c8074fe987663fa276bc3b71dad0b7616e86030d893f660a9815103fd165e2cb8fd8a0a3180c311500180323d7c800504f80ea04c4082504d9d7a080c0eb8171097d412e0a080d7091a193420350498c9e3b02823c14507723fa2822c52b0a85410e0908434a08304fc17c503f803a06942658edf80961a8676f815a863300a400f804b0d420c6281ec0f90c2e10c281dc6890bed40e6044808b003140de02780189ef73dec17b503581de180c1545033877e3b027f6c13907423fb22e1c5c301a2096a818c455020940be22e8f94a047050c811502d834a3672815c4551f2940a6266831c851b0a343458efca04f409c8148da5034237f2814c1af0352364a813cd271a6e068c68a502585a23f9a7cac2bd1f293a9e7538406a0470b4417c495388a2114c21d8952a04308dc7cf501f88a2114c225894a85ff0b4417f501d8512193c77e501b85a63c727dfc6710c0211147df5019851e3c12382c55f01320e4a155c2ab0e0a1c3a7bbc13b1eed405e1cc83a711ad07d609b81f50cf63c2438682f69fc704c433680751fa5146e3628fe28a331464250851a9df704c435986bd1df53b9633c81391dc905de04a817704051b0e36180ac8e87157c3a1501583fa049c13550138d221232808c6010c45403e108856ca01b1d043b8500b81ba101a7c5c66f1f1540267af82028e87026410146c18d821d0a803c0d10b861b1a802c1230db5400e35f81048e0f1af43834f9581de180c7ca8104a003075475e4fc985923f227ffc1d31e2702647894ffd8d561c927fdc16109ee07127fcc03500313fde09180c49ee704ec7b94ff58112030a3b0c7610edd1c2e385841c9fe70bd47f8c1051fdf1af438a4fed810a02b27f5cfb506393b962a480851dc93fa63468ec09f933f240e982ff022e046c7e34fe78d1e3c627e2c0ef1f893f9606b84069f8b0af47e24f1d82863c72361c6b10d851cfe3b0873e9fc71e142b64fe189ce12fa7efc67105763e6a7eec5cd0cd13f6e1a1854d06f53f662c986689faf1a5c3654fd5804601ea7e9c0830a963b927e8c1d31f32048c79b4fcf857e19c417a4ef582623f2c15e8ef49f9b020c10680ac9f97115433783489f93074c325864f0566048c7cc4fc79f32195c1594fc58c060aaa3a7c47b0e9d3f0e3388fbe9f831a3c2bf4fbf85ea3ef63118fbb8f221c3a7dcc16d04d2049c7624fb782223e6a7dac6d30e493ece230848c8c0b18141a1841c9f63021c1be4faf8c2e10d27d6c13f1f570a5477e4fa983ce03027d3c53d097d3e9603e80189deb180c22a866f1de93e8e02a8fa1827a02f27cfc0d504cd3e7610680831f370bd47bd80ac9f2f152c1078f969f33074c75e4f979efe1e342b6475f8ebe1ada7cac6230d7f1afc3d44f9381e618141554f91831e029a7c7c0d504d13e3601b81829f173bd41a44efb9df604127c4c4e903053e1e279833c9f0b1c2c3d34f8381f2185c2194f818cba101a7bfc1331efb19ec17a4f7b8d661c527bcc08d1d793dde33e82f49eeb023478d4f738cfa0bd4779cef306913dc63c3856e9edf384c1b68d589edb041435c83489ed7182c219478d8e2e1e327b0c14509193d5e1fa8df29e7305147604f33806a015a3b9c3490ee61e2a797c08d03a63c6e2aa8ebc9e27157c75e4f118a9a07da35ac0af0d6a15ba786c6b10d753c1e34c87209b5f0d9c6d74ef9824e03aa77ac6230f221dba776c19d1b390c061718300806b00cc01a812e9dd704fc77e46c7822a1b1a772c0ad0ada1ad635a878c9daf154c1c94ecf8c021dd2751c085015d3a2e2aa81fe94831354788420182a208023d9c2e91e651ec609a8f068f5f007477247ad80c63b3a3d5c2db1de91e8e23c8f568f43007c79746098c123bb23cec2e11e711e6e1748a408f2f085c789478985b63c6a3bec3031e191bce29186f28eeb11c477c476b8d1a3baa182c3050ef91d962658ed282bb05240ae4719898e3b5a0abc14902ad0bde16d82f683a305340e841cf829a073a1a6c3070699120e09b8ea2869311bc2414329860a0ca2197c305065d096e16f825a82d7052c0b541678296059a0b4c14b02d105960a5816483ef0b840fb4257860e0d22115c2df04ad05660a48158839b05340e6414f829e08aa113c14f044d0f4e16d8e8a85e70b6c17942f185b60bc218dc30306350c5e1818316863f0c0c18f430986120f4a195c30506550cb6182832c86630c1419843cf86120f3a1ebc30907ad0f4618483d0883b11c420e437b88ea0dea360c7190d811c5e38c87168dff1c6437f46ef8e321bba35ac7190d6904563ba81148d7b1dd435e470b8eea1d92359c7750d651b4e38586d28d571c2c35546a58e161a92006c76b00191d6e3b5875a8d531dac35447518ed61d423c3c7890f0d1d063c487408ddb1e2437647918f461e823b0c7a30ec11c163d187048d8b1eb4362469b8f5a1a6a3afc7ad0ebd1cf63d6873c8e071eb438147838f061e423acc7830eb11c263c187088e031e0c38047478f2e) (ReplayFast.packedGroup 6 0xb121fbc4dd09fa07441908007211200940ad86d10e460c6c18e86a30d921a5465783f7211a1bae1208b4687ef158c17382e907ee00dc0c384a10956150c16b82e705d200dc0c384ad07f2091484b83f10bc631ba1fcc2e505ce08ca1fbcb47212e2d041b281c706090cbe108900f0dd61e72003cbaf17a20c0c8488007065e1a5438d83f717aa090484b8ba717961dec58d83f10f410fde18183f720aa2c6c1fa87a087ef2f645da81890bba4182197cbaf21222f440038bd9176a0cbc5e583f7174e425c5ea85df20c206240d8905516350fde5d78bd104822f541fa85dd15490cbe5ec8bb5065e0fe45ea83f7063a1c843c18b39174e08d411e8ba11756161430e85a896730b9c17185df20c229ac392c26f14410fe61978bd9176a137412083f9174e1c94352877b163606c4657477b97b22ed482a818916710cbe5ec8bb509ba007c58d9055211a06245d39061065e177c5d5824317a9001e5ec8bb517a213743bd877f0d2a1c8c84c8bcb07f22f541fb831d062e008c003836516960ddc5dd8a5f8a523bfa1fccbd9176a0b9c1748e9b02a213541208243174e2eac197831d06360fac1b28371178a2eec5a5858d0a52019c25f8019004e420a197cbd9176a196c09282e705d20b8c0008023003e0cbc5a58b1b07f200dc5ce818705da12b48418f41177610d45e283650836297a84ccbd10efe1c8c3bd909917aa425e26a9096a1331a545ec8bb509ba0c0c32d812505ce0ba41fa87a1063a0c5c58d80010046001c01b908d065e2d2c0c38ba707f212b484185df1e822eec21a834315f5425e17382e9048218dc2dd84ad0302061c01b81c6a12b1634849c4d520b142463298661052617ea844c0252112056a657c02b00952db60f2907716da0d9c657508f8b1a3d02846c1b520a9422e7eb84faa1131b2c34b9060a10f3fac0ad4bef85ca0b9c1748bef030141a60d49068a10b01940ef50838956136c77f83770659420680b81589673178c830430597b20b9c174817f03024154013800f09562cd459c835906ee0c1283fcbd905ce0ba426d84dd030e00dc59a507d9da641ee3688723063541e6352804aa0ef0b9417490738a6a01c40ef506980563b7a80bcfd709f9300600e8ede97ff13fc3c086d317d92fee10c821113a92fce46588b9041e239a5f7c4ad04652fb600e815c97cf11d4043811497bf1b2434a8304801b00343684bdba02e2a541ce88de97b30b9c1748b9589e6010c0c34b5196a2178c2f08d0696a331c42ee8c74963f14a477b41d183a241ca414c00f00fd07465ec8bfb03a20dc41b28b5117de019c03f8b9517b22fec0e8836517de0dc45a8852906d62fcc5ed802510521b443518eff06fe2fb404d80b9163e00ac0d0804883a32f645fd81d117ce0fdc5ef4be7972a0094266831f0e4a1b4c7694bd997b22ffc2698be703a241dc1fa8bdf98020904121906917bd41de5ec8bff172a134c5f39075804a13348354bf580ba1b44354807a97b32f645fa8b9520de41ce1908be6a0df131c01283e720d73fac7694bd9972a131c27b86530cc22f6439b8be7004a3b4c3688723063a0fd460082410b1a17ec82cc6370b752f8e26e832897bb18dc1224bd9972a131c1908be7004a3b4c3688723172a0094263831d07ea135460045a3883e3bda1a5c03906790b0e02f8523069507460e88bff20d6090460085dd172a07445ff84c717b206240ac86cf0f0641ac148824118020b0c11e8be305ca0b8c51785a3057a249a5ecd06b04823004161823517ba08f45f18b9503a22ffc26382e505d20b8c837905902b2260436886cf053e1aa43c18bd90b4614ac0f282bd03be2d4402c807100420c8403d8bef06ce2f9a82cc1d117fe41645ca50718d9e1e0c2d1506f84821774600506b83a22ffc5ef85e320d62e540e88bff17be069c17282e320e22602835d06f04762f745ef8b9503a22ffc0d384c702b2090c5f186cb0d2e0b8c14f8bd902a641ac2da85af0b6e41c43fa9073132e13ec29c84db097d41ce2b19044a0e307440df506b972a07445ff8bdf034e0b8c835506f972a07445ff8bdf034e194c33082e3180217d42ef906b837e2662833c58d0b750b0e2c282c317b93f8617282e71daf16641194a278a52150a161c2e505ce160411941d1944e07441218c01172a132c11e8bdf1da61b3c38082c317b6067c13d42c383a2090c600823d0bc22f7a0e8cb9505ca0b9c0e88bdd046a08ec5ef8c010466132c2c082c3144e3b4c367878314cb17842d34a27972a00942698be685870b9417382330b322fd411d83e9180107465f1906b04462e5417282e905c6133c0e881e50a562d445ed81df004201640388bef058620a436886a901d209141918be706ce01ec07e82bd17f618dc5324829972a3b4c0ab84cb033e30041208bde85870b941718a2706ce419a0e8cbe3099e2e54172812b05c62f6414f8827105207a483784d317ce13340128ed30d921b3c36f80c70e123ca40e882c317de002c02c861b0a523bfc0a7807f0a8616047f08ed6a0df0a7c2678b9505ca0b8c24a849d0a3a148c5f78067144e0d6c8378ed3004a419a837c6c90d9e031c384814f05820b0c066845d17ea107c5fd506ba0d62f6a836c6ef0ef141ae5ca8b1f0256047417181a120da2d4405e809d20d6228a836cb95163e00740d081570d9e1c2436486df17c6))) (q (ReplayFast.packedGroup 6 0x59a12dcead018e096a2d4c1e716cd163e0998ff284f3033413c4547899a009476942798b0e0f52113c24904f1002e005814e819701445d78b4b0a8e176c5d0858f174e09045ea83f50b0a13245d5829f0dc6032c37b85a90f1e031c1138bab053e2e9c586800705ca0ba417189d11452245c0f681f102660a4c48946f785ca0b8c48b82bf14511b8e14f8585029e1bec37b80c70ea21b8c3c785a90c3a2f2c7948bbb163e106420f83d51789244e00382d904a2058c08a8715051e0b94171898113121e8633b82f68bb7079c5a545479696151c5d085db07ea2f522edc5db1732001c12482e505ce0b8c1218bab173a0a7c17689fe8a8f2e84003824904da194c17386610a8e2f542fb85e114411e0609b8fde8a8f0b9417382e31412280c1218bab0572244a12dc167093608a2028c0510a8e096a2c7c5db1731151e0288b4b175e0fe47f08235046e2e9c5d584b312922e645e283ef0a8e2e7213dcead02d1096e17282e717aa163c119405180a21334265823b1955087e15e89fe8297133c12d4051843e001c1fc84b3046a08dc0288b6718b606340ac86c90d9a1b7c3788949181a31dc003814b013630940f682ed0435052e6128949181a001c0a581ed0de6323c10ec06700fd014611a8007004a01443ca86d302b6062c0c68c1e80a308d41fc858104763f840288b7d171e2d7c1f78a6480a308dc11a83f9094a12cc256823b1fc2088c0aa827b0f021e842eb8949043a01442f08c0880a301442f08c5880a3175c01284b9094a12b4003814b0eca1b2436f898503da151c3798c7118ca145c033805100fd26162f08c1e8a8f001c17482e305da07b44eb421d804a001c6838547190e306c0c6815b0d9a1bc4288856318860bb40f6821c92930b9417490848f433f8411d8781046e08d41fc85810b4e321c17286530cc20b8c2fb89488f030fd41f38cf684f7009411b823507f212942c084ad04763f84588815b130a1b3c38087810f422c8c1f78c8104f60bb461b4b23804a2c440ad86cf0e02321c13d82ed18851e8632986610b4e341c2fb87a08f0308d41fc85810446151c3c085a69623001c0c6818f165926162eb8237046a0fe42528581095a08ec7f087a1000e05841728cf11a0e32140e183ef0b522c4415d89848f43001c0b087a0962f001c0b081bc96230b8c4c847a1837a145a3c0c2351fc2088c2a383ef18d5087e0038191043e009411d823502ba1b2c34b800709be13dc5da46ff8bbe169a375cfeb02b9087e003819102b22d9c36486cd0d961b7c75686f10d2e1bac597800709be06442ed8c0d0dfe13ec612800709be06440f68169043e08740b38027013609c402b828f18b51bfe2ed8c0d000e137c0c8814b0ac630942b381ed192a05a437980b90062323c644837f077d1bae3648ead16ce001c26f8191005205a42ed8c0d03da30922edc2e505d214ac84245d98bb2007c00d8b668bb32cbc0118b168b3f137427e454798ea08ec62343f785ca0ba418141d1a0f6056a003c1d107ee001a290c05b00ba303483b8c8e87ef0b9c1748f3b036e06e4162430383d214ac0ef42c582520474075425b8af21442003c321000e032606484c7098a2eba064cca7099a2f42003c32103a22f6400380c9194e32ec012825b211a2d140158edf168a068461f425b98e2096c0c481a520aa2d1212dc02517b232ec0ad86d10d46096c6578b4484b700940ad86d10e460b9c1748037030e12842569063063a0fd41f88d0720b233f2064c1d10642001c32986610192175c16285f509aa16d418183f706060b9c174802502b6422436586970a42011c12d84db038e0602290cbd905ce0ba483f8b3509f600dc2b18187060b12ac2a143038312069c0d4905516590b160e88321058a175c17382e9211a0a440c084db0606096c0d486ea84b7009412d430385d20744173829103021284846832119562cbc2da81a907ed0b162eb865305ce1984174859d0bea4234148818109b60b1459781a917fd0b16012830504b7056c36586971e6903260e88321000e0524162878106060094182815b0d921b4436580c70d461c8c34b8b230efa1e845f78c611e6a13f42ec85db0b3e127c2a38caf04da07445ec82d916222db46098235047a14846278c7b0ef20a7c37f814f044e032412d4c6185ce0ba426d828f03012fbe5ec82e705d22fbc26d84dd030e3184013903e97df16745dacb511e692c8e0038025060a056c36586970b3a0b9c174907f164600dc8468187094212ac2568b4109fa158c594c2d70a852c8e5ec8b350bba4222182c0250606052417282e705d206240d4817f030241545f7907f001e12ac59481df0b0a2c8c76986c90d2a127c29183048f030c840e8878102b21b2c34b81d117b20c8464484dd0e992d061fc8244967300948354781831206a482a8b2e87ef07445ec8321191213740a482e705d2056436486d10d961b7c34a86a30d2e13fc27e85630ce6150c25585290a56061c6478c0d004e00dc379832d165e152c1bc801d065e0122162c1d10642001c1fb82c50f021b4c0ac43f78312069c0d490550dd62cb2162c1d106422f641628c8909ba0fdc27f477b89aa16ec22bc4b30a850fde1908cab0482178c62d42c583a20c840038bd9004a056c36886cf0e461c2418e831b07ee32fc5b68c130476090c84b8c4f18f632dc14f845908ae) (q (ReplayFast.packedGroup 6 0x1b6a3a6c67d0f551c2e04283a30a920df20a3c1472025197e037842706b5127e33f85f2883704f43d1903687db1a2c5b243db8c1a08b416682b10242098a1eac4450c0240447df87a702161c2a1e6c13502050c261fd83088003000418e4345898e41a218fc72f0da108a6114847b08fa0fb2114c345164200742638edb04520c7c1a28b210352131c13c86cb0d2e1d32114c4f704510f2e23b847d07790d1656b83cb196611dc23e83451732127a1e5cad717722b5c616856704f2131c0d19080868b13dc12b427989ba137c1e6831f0bba197c27b86510be60d141e58279051e03a44db81a916410f3612083ca868b137426f83cd063e0f6c1918b4f07ce0d121e6c4dd09be0fa45b88b4e8797137426f8b71169e0f2c1f383e9068a0c8c18f43cb89be13745b88b4f15f613dc13c81a704ae127c249849b08ee11e43758345178a0f34191831f166e1e3c3ca87490da6056c00183d5083611941e546eb804a1baa5a7c47b08fa2fe47ae8cb4966f124c24d86fe964311ec23e8b371eba2c8257dc47b08fa318c7ae8be0893f11ec23e8b5487d70094843427988f611f424f422984ae0f8c23c8b7104522f245a78b1f06462f545df8bb3179e13141b283eb04f20c5a37ac6a50e6108a61148241177508a65ad8afb172e0f8c19184c716e20d1464f8beb0482317c11d8c4d0b0e033412482290dea1be426c86cf02d600040ad4b0180523b7a57dcb7116b62bec1918c9e95f711f423d8f5d16b6090412b8afb0646317c1918c8d08f22c7c64983e317aa329420d847b08f2178c1fd8b0096b72e5c1f184c716e2095c23c802516b6056c58f86d10e460c6c18e8bd507ce33bc1b28ccc972f0f8c0d181a70482308257dc32316d51ebe01487ae84af2ed412b4acf8bba13ea562c0210e3121b61dd8c988d830eec66442578be2095a349c4df005206740b445f188ee11e4232449f89be13741f6cb971eba2ee2193cffd0635095e193825707da127c1b48b710ca2197c23c85f30be2106c1f28afa8be333ec1f98ace893f095c19383ed06d22dc41f185dd08ee11e467d841b15ba11ec23c840f15a50fb61f18cdd093e17741f6449f8ca2197c2f943ed99ba2dc466683ed15490f3623d847d09be13745f88f5d19610dee360837a868b11ec23e84df09ba2fac7ae8c8c863f11ec23e8c051eba330a12bc32704ae00845e742579a0a2dc4677858307c6130c669805d093e0c8465283ef06ce11ec23c847d15922b2c562831f079a0d1412b871a893f05245e743cb88f611f426f84dd078f2ff47ae8cb8864f0c8c5ff83c70796329212bc727060e0c9c12b43cb86ce008c1f184c507b633bc02e830708f611e423e865915922b2c562886d063e0f2c1e683450e360c9e349849f004e0c9c2f8465987b60f9c67743c797fe0f1c1f8865897db11dc23c844317d919661b48bee878f0da41ed865908ee11e464f841b078e2b74227893c97ff0f6c6668cd319260dc41f58bef88ee11e45658acd087e24e25f6c44f15b92f660d3815c8be3136c2f88cb8974b0a7c794427988361c6c3a4827904762e925e2c47908fa0d5a5ccc0b907792b5e23d847d17410f8e5cc847708f20f8c2328d0087c72f6468583e319b22b5c20d83ed17892f661f18cd908f22f54680841b07ca2a7a5eac63708ee11e42314bcb86ce0c7a5e2c47708f22be4328865f0be6103c57d4b9996e233d21f1cb9919ea11ec23c847d06aa12cc1f14bbb8ca2197c2fd4b9995ae0fec65e847b08f211f419b83390956003c1ae4b8d84ce09a41178b0382ea12fa575c41515d31d5c38e4ad795ae2ba423c847b15a611dc56a853f15b610f42318d0095d32ba423e847b15212ba65da8cd908f611e41a18aa895af2b5c23b847b08fa2bac5748ad507362e62575cad708f611f45c6847708fa2e6256bc47708f611f45818aeb15ae0e645ccc3bb19d12e4e35082f6971b0e7c5484b638cf60bc2350cf710e25013600d809d0d4201325adcb8d17262d6c2f1824116c52e060f6816896b72e045ad8b8d098a2e643bf872317760c725c0c3e716e22e025adcb5b17192e4e5c684c517260fd42ee8bc517763d9a5e2c47b08f216042c183e317012dc623d847907b90f6e2c683da96b72d3c0d18b5a96ab2dc47ae8b54977700945a74bb588f211f45d5c52906a92e8601c83389733131423d847d20c22dc47ae8eab16a92df6337862696e711741d48075026219b415f82191f6e3fca5b6c61701f20aca5b2c13f05323bf25afc151037d2d5e0218f86968b1a1c2fd4b35850609a227fc4c50bc6066c27f4b2d806205a2591c5150a2e154c2f44b1189ce0cea510c1a3202d0f1e1e3843714412c362ee841294cb182c2164a21885a106c1b48aca940714a41ac49ff8a6a0d6a4c2cfd702b525260d48bec865b1374015832c9227035c201475183b203d415646f78dee2d7237dc18b02b51bde37b824316c91bde1208025099a3b4c36486df018e41d437b8b5720ee054c75680070cb6194c092866116be09240c686fb045216042c38b7d06220f8421984d50a5618dc84984bf0a8614142fd46fb82a6001c00480cd02d62df426d84df062216345c484d10a5612fa37bc29f1e522dcc1f883e717062df4371c58d0daf107c1f045db804a40a212dc4cb0b0a056c11480c70d91059e12d86c902b6125c24982290dae) (ReplayFast.packedGroup 6 0x27663e6820f0f7d23e64f9820d14c123c67f283851d81233e2b890a2917723e447888ba917b233c45e48f991f208441068a70919f27f410c88ce91f3276410c89f6917b22f447c48f1919a083c47849df93be42dc85949fd94ea08344fd49df91c2232410788b691f723ec4ef8a79041a27f24efce8d13bd23ee85c88fa919f08444ed48bd917a083c46750b99d1a234a85bc2190422274a85ac01500fd166e4f5820d11bd08be117859aa16727b41068a589ee3195c32e8f70a16318dc7b050af8c763d823a8c2cb045a1d42856c6370ef542ae26a8542a133051404783b5018506d613381b504d529ee0368a7a850701541415091896212dc2b04a778cee0bca515c30d071d248e4918a2b057a29da48ac2bb12290e3e1879001011e0e3a80cc08b00893b8600e8ee2996f3b840ab4a7b8a5e077a516c4eb066d046608c8cb6924b29ec49282bd14593a9e7ed8ea6a01b04648064283827a40641415035a132295a5e2c86510ba103c42b42838506023c84890ab00fa40d409e90a91fd62f142548ea5003203ac0db8044a1530a3c0e35099a1322ae2141c13d0506034c85450a18cee19ec55f4283a06a428414150ab827a3e8c09390a9851e03aa853ca5314b610345285035851e40d4773812701a63da48448575038942962078a529a0304d4680509189d6424419b50a3899e3faa850c6650cae198c3278bd51fd6128c2b0509f89763d0256ec45d08922b72800c4af20010a0e33286570cc6193c14150898cca195c331864f2111427629683589fc304cc7f0509b811e0eea84cc20f13d50a0e0e381c10506422284bc06300c204ba01ec03d0675424604783851ed142362068aa2a1133d140c350879fca2afc2078aaca10b138c27681c48f3f16fc3cf4f359e6a1c32841cf69024e3b9a7fbc1171fed420609082669ebb295c7ae8a4ca0ff048c15a500b8232402a83dc0cf04d541ae22987b0a0d309b40de50598b62166a80ac15302a2055480a40d98cba036476880dd17723f3c2044d239a4606846c5504d89d632f2824c4e30a2940fe008833aa06b015406a82831dcd40c61458300a05b05440de502984fe3eda810c3d90b35404e25684b30ac1404608c8404a01b049c062500b824e030a7b3c45b1ecd400e2da85f6a00312d42b04ffd845a0ac27f9c15102aa09923cfc2dd0c060af43cf86209fd7138c28847ab8ab61eaa7f1c2910b5e40ea7f0c4590ce6168415f86271f760bca63dcfe518f61bca7efc16f0089036e202840101b60cea7edc311061a10027e9c0dd04d63b247e7c1550622166425f4fcd84fe3e7a7e5c22f04cd3efe14985f69f6f08bc7cf4bef82a6054464641ab97de06ac8134f9d85362d127cdc5731d813e5e2d086209f0f03cc39fc73f0c093dc621a812108113d9e31086bf8d7e040a72fc3431cbd3d761cc8a4e86fb0e641be4f3d82c206fa6ecc1a3031634926d9cf3d1b66062c6ec47999f1a1e6279ec1a3032e362a3b5c1af032a06846c6428985121daa79ac5c105b93c2e1168ed09dfb03741354ef389be405c2a34ee985163baa37ac6f500912df63c88b7c8e5f1cbc5964ee584fa06fa6a0cd41035e068c68c4edf824209aa76dcf41085935066d981a11a810f4e33e8ef307a532d60158cb50b3d3b4e1da8f389d6f13841984eaf81f20f82755c01d129200ac7704985930a167a754c0dd04d13a6e012815a84f709ec36441d1804a0742054cea901512cb62708b2c9d1f04cc3c4c2bf0f11333605e8ccd0181042e0789003202104260a29048820f041c08581089a170e5c7604d0188aa304c35c810899fb3d7478581fc99f70cec04a81fc99ef3374021855f177133d60d681931b1933c601f818499df33bc69b81971a3d33be0d781951b9933a60d581931a213376021818299b334440cb8d1a8dab137c34986d509f933360a283ba9987193c32e85fa997f035477341699d5e05a2397c6d90e5e3ba265ec38500860cea65dc7110dfa170a65cc1411d8132de09380bc996b3cf40244cb382863bf259ac16d166932c6582808d0ac1327e01c8b10991b02340fe45698ee21e1c2b44c87822e048c05e4c8187023bfa63dc03906750f5633883d498df3f648004c638ab24132630c2111fa5317e09b8f9a8dff130c37f46f780a21bda375c4c50dd501360d0804c865f152c1974c5987463b92627c1352061313613f9020988f0ea47f14c438cf63e5a61bc1371f392fae1fa8bea9777138c5dd4c2d8042056a5e5c023179513fe26f84fe97cf0b845f341f5843207d2302c0871fb503ce0798604980b04dc7e64b71899a301206cc0d916e12fb622c8bec966b035459a4c21857a40d260dc1331f9d304e09a8fca8de70504782414d829a1bca3b5c2e30ed50f4e33e83d298131a1475b4c05804a0c6a5ffc1170246030a5f8cbf117f32fe441b82b90fd12fe615d82bf0fad2fc6413884d057a1f625f7d027033e06b468d4beb89920c725f0c5d520152f5627184e50cd1089e0c682269793074c5b6437d869240341be4bc5895e129c2884bbf80820ce21aec52d06b92eee29284cf097d2ee6275833a972f00f40974b7182e609a25b2d02716b706ac0d8902c96ab137c0b44b4f800e06440c68c708def1bdc5b34b37800e063c0c58b2496433d147478184960b11f4047812e95f711bc2398b048f57155c25f47958cae)))) (q (q (ReplayFast.packedGroup 6 0x13b62b08a7b0cba13b41c7cf8f19ed04662a080130e6e14fc5c682d70ac23b0c1698119178a0e3c4408a1d008a091431b8f60978b19747f2807d0c9e3ce40098ec3171a158453d804f17de2f1400c411983ca004c0598b8d009e04f4332830d09d613b419e81fd0e9e193c79c853f0026013c76182d3171a011408c4c478422311a697c1d91a5d33762a68fb097d7007c5f54cb18b9e40a2591c5d51d512abe2798cdc86f711d41bd4a6388fa2c8a50ec13d0026013c0aa8fa5143928ae09e8a1da072030a503cf6514562aec2058aae92ef25dc50e8a0714c5287613782751439281e1398a0697ff19945ff8cb1018534466e1818d1b3933de6888fb504e609d450244ed89da33da7daca1904de296a7cdc385177115862b885609efb06446dc448f828a123a692cdff1bfa37cc6a884c30bba0fd40118d249ec337e46fd8f6106d637ca7b0cdfd1b2636e47b08df29ee30dc41b58d649c5317842f18e2894573d942088a2a9ecb2a84552840f15391b7636e87109ec306447db4eed9352269c1d2899c82332e342b08bff00fa00643fb884f10b6217c1d281189d8703a40094e239b660462118c2310ab1376601c8bb89b1b366c83a8e109afb0d7c7004045808a35f44f6820714b135f6105821513a5220601b88809a9b0d946be4af9888e114c57c49d180de10ac07d490f93a2275c15c890e9a9735341af8d4a9a5f03d485c4d259eca16aa05fc0bf1c152c161b783711c2127d6103821513e904666cd8e23032236fa05fcd95032236ea009c013017e15cc06040bf8026193c5828145190202fc80990912002349408c497984e225e2692c4ed216d04667b084611fe6046268ed08d1559346e0998cbc8233046405e90190112006205fc145076a02fa640c08d017927ee2768180900b2014103821513f51dce33c87730ad91fe664087f89a2326344d5827112e91fd63fa8994997b32f417b4b05802619940608c8702320eec09e8b048ad319e42b483489367349c6fe819d1b7125de4d9898f04e225da66cc1191dcd270665e8f7c92f726544bd8271138132fe7cd8a88997b1e347c242fd9d86280a169c14305a60bf2640c76b1bb23362590c9671322083c4da480b841608544054a75834a3472449c5471f6a2dc2117c6570cba13b40c28881045e1562424c8931092346c688819b1a29212642481a7031a3492424c8491a6d224e44981b1033206946c648939126361c0ce8da4912706a40c78dcc910313b40c148498322347a3fcc8131a5e1fe4689481390263bb46c248138352063c6e1480d9a5e069c68947f98352064468e47ed8ff2085441d40138a7e004a1ccc99f0732269a009cb8d0ac20b5c009456189c611962678514802714945c6901b0cae193c0098561072e02d405d83bb1902157c1c2854100fa11943f6880d0c7a16c43d5804510be085441c480da0362e3431b8880900b29d410589da8feb26fc10789688fdb1fb43fa8849041620323fac215040e204a3f6c8050fda083c3fa48818abe19744409035008a3f948438215214d220632e849e88cb150432b864f0cba119431e85b10b6a3f945e287ab1102224c208886288cb406c31b865d093e19747f28437178a429c232826d0e9a2a8455d8a2b881a2aaa2b0c07d027a40347fb8665018a2c14045808d1456424400c4109a01a3fdc0628b050079004e32790b1002501164b0898d041e26a2009c6570c9e18f423081450a4a2e3408480b5076a15040f2807d197a01145f78c8d002609fc65f40138cca195c331864f1642004c2ac823101f5011603e86650cae198c3279001212215847528f45008a3e9265ec4eb197a32342b04e9185723dc2403ce91150d1ff63fe88010822201a860c9ab134e103c4d150a390be21842ac509f87322a5a443c9ab134210444d348838c9e19748014881910e220c2078880a10b055400c4ff387c23fca840c59907c11a9e35381568d4319ec3508f7e959710fc5655059957e09c450b4f7181de163a232c65708ca3dc479380eb086a427c7524f718cca1d3c2118f709fe7197427580db14593a467488ab89f97195c32e9058971b2e342aa8055051e42a4327865d2006428a17bc67b05ed3ede26681d09f370e7c53f4f858cf615b25c6c53f0c9e149432e8055051e42142b0808f1ed242a4801814a9127224c444840d11052c0e33d856a94f7193c32e85b50be9292e33d856b0f1a3df2523c27d1fe62e324aac27d1fe603747548fcb160524664aa82bb057e24624aaca4705722552079c44501e51afe30180ef0d7d08c616b81d304623d4a4acc07303d11afe35f8622923b02e479c48f18aba16c485b428385060aec15f891c8507256415c8a4a81b3193c06c81411f360a0a2a8c1410c9e197447840d9850614f42b885530aa2149432e828f14f63edc7f9854f01b22f12723c3671c8d29ee14790808a5b14b41c0835480d31994331852f03be29ec034812e9edb04e47b640f38ce20aec0798f8520a13db603a84531ed942fe03a8f949a67359404e8d32a17b054c0f44e4f806205aa726ce4d0bba393a85dc5250a8542e616582b28507193c7d6828313bd42de29290b38a8212fa840c1c7037e00dc8444eb78f22187a746c1c7037e014c0c340a981520d2253ccea501d529c60dc80ea93fb2f6c46a49f78cae1974165822d21020ac24f9c0311d6d) (q (ReplayFast.packedGroup 6 0xe5c8688333061a1d1418b846f080a19542e683890db60d3c42d84be8713048c1c48434a1a3100c20081270cba0e4a554c47108e62aa2808c8050b9240427decfbd05e5433e7f782f29c2f385c25f5013872e3ebe3418cb88e8b11c41cb83af1f5e32e434486830e89401623a8471200a2a4c542808f07522372802c47115653ebe238846f15612dc61fa8ca8885f10b4217865720092ce607c8fae95e311d42398af095ef335c1af8ca891d723ac1d48af6961b2b6456d85a11591148e23a84710a45184e54c85a11535183e3078613097d2bce047839295e32b8457685a115dd2ba626490d091eb11cc2378aaa8eaf23d42d088f28e8f01bc1ad4745953e2adc2d08ab48acf13942e684be8a472bc42d08af288270fcc65143ad875a0c5c39b43ef857e3f0a1d8c529097d0eb63a383af0a460db41b583ad09862ba4209806707620fd41f78b3917990fbe29485a316722f1a1d8c4c308ea11bc1f790d1219200943a58b9f0e8a159c1d8807e875b2ba42098b85161a2dfc1f790c90e961d5c1d64b0d883e0fd48674ae98986435a18dc023068e1ccc18d44138986104c5de4523875e130c574405f88ea11c402f852306991d1e5d88747166225243658697176206a41d784c30bba2dc42814747875e11cc23785dd0e8e1d6e368875b082d1d1e1d78bb1098603a462e81a702b10ec604d83b0862f135c18b44c18d12404a1d6c47308de2c3218bc3af062e0eb45d884cf1952130486a8c2708ea11bc2b381a30e8e0ec286acbb1099e32a426083a9184e068c0ac86cb0d2e177428143ad862e2ec426784c1195211d42378c270ace068c1d687478e8e056282ec5e120b92dc62b38c26862f0ebc5b88317098243541b58bcd08270094239846f07ea1774209831ca1ab1304574431796e20ebc260831706da2ba218bd0d516e20ebc2608b4d21b20fbc86890c9003e1d2c34c87290e422f8c18b835f0952129c58e8bb7177a00e458a50d9875e2dc486a8b4d094613045e385a3177a435e1af8ae988e611bc1fa85dd062e104e5748412a1ab0ebc26083f516710d1e23a8471068d434e575831c96e32dc41d750cf88e22a7a5b8c4c121a6009486890cf21a62dc4390875908e611bc1fa8414a19f0dac86750d187de4342869c4cf17a5433e1b6835f219d434618e8f072191433e25184cf171633fc66b85a319e5432623884730b060f3a843c06100ce1b6a5f1c47508e62f8a1a3c05d068d1ebe34684888efb1724795471f80560caa1d7c3af064232b21d7c47508e62f5c266871f16920ebc660802b06561a5438d877d06da0d7c5c88cdb188a019c0d090c8875f2f5c38f8b490f5e433c1d747af97ae1c7c5a487af1806010c186815106da0d7c5c88cdb162b019c00c43af88ea11bc1d7471f97ae11d42378c45162a2e441b680a3075f2dc438f83ae962b31145eb84cd08ea11bc58a8b71210e1c743a283af042e074258acb1508da0dac1af8d0319b62c7c29480671dfe109c03f808f1d991d1e3a386cca10f11d42379086a19f029462247af988a133405287ae8d0b1a1417d50cd88460f841ee85cd1fc9432e0278ee68df7133437d50c9803a01fc04d8ee2a18f1a247a44bdb8cf20d221e9c13b07a527f64fe8bdb150e0e8453f50c585ce172c3344fa78a723e9a4ffc07113fd430e06b841b1ed142ce02190b2a173050424550b78a16141425f50b389e60cea858c5d1080d1dd625584a30a2d1d7e300834301e21dd43af904e9f8b03bc7e287078e0e413a82ec4cb20b9428e2ca85910cd142462e686690b2a1022846ca031d66024475e508796e21c7c1d6403d9622139c01e80431d891c7e3a3871ea10b162c2c486689e23021c788506d899e144281fc5c70b8a12fa81ac53b216515b62a483a30ad9402e09b900aa05304dc042867b0a920e8c35a501985260a3c28c4287850e3e3a809c5c90be5402e7bd80aea0030a6c0df4ff38766154c7efc68d0afd389e1a883949c2f00541ad449f8b5a127a4cbc3ff00820cf24b5c5c9080d22b67be896b115a08344cb4d119c4e0fc470b4923924634440d3819b1b093f2e27786689f6b2f542884fb189d206f27becf7d0432083c44f4f7d92be08444514a2d96ae080c2af8a2c9ecb1a242464f619fb200647af803704053b0e0c5819f1b993aa60a882049c3b004402b4d5b826e2702692c0531fbd32de09b82f497ff11d4170854d20da07da5e2cf7b015929ee0de84e90a2128ae2568510943b12c481f4957895a00f2491cdfd1efa364a48cc03900ad23fe298835491030504402c6891d811fd628786870afd1fb604e8cb68293139c28a400d8292063c014800d02ad158615d88fe89db24044cd82bd130112e615d8956871f246449142d3900a1fd2117cabd14ae0afc49841199d4a106a009cec3171a158453d80130a82013c09e82d30c9e197429f8737023202e405b8f9b1fca13b4246863708c20f7425c838f0a821cdc25c82d7217a158453d822f0ab21fb471488648973158430d84b9008a349225cc2d7217a15842a0861b045e1fb4692422f8a8212e47e5822f210a07540fe47ed8ab21fb485144ed802604640278f9b1d862e342b08a7b0cba3f9450344af9c2a356c1b38e1c823314ec29f82d7027a04648058bff217a12bc515411980263b0c5c6856114f60b4c32e811909da2f141c7c881071d) (ReplayFast.packedGroup 6 0x3094061835700e63bdc0658f2b07b2062c3f583888933327c332812b0db60edc02a83cb899e05221e3c4cb20e2056a1abc00703da303212bc5b51575074613781631b7104b649c8ad108aa2b3208fcbcf023e0c84652411f823e13340968b4306ae0f1c0e882570af233921e3c3570ac604b45a184cd07c6126413c901712910d5e0968b43078e1334012811f08ee11f41ab825719ca0f0404d8c3d03423b8a1abc12d168613340e8c60903a1095e23c847d06be095a096c11f08ee11f45cc847d023e11e4096825786ae334a096cce5099a00941af907c823f095c24c81890796047c23282570c42126208fc12d023e15e406143cb879611dc23e89fd19c918862748c3d03162ff212bcb8704ae2e1c01084cd02b61b44391862117962ed4669462187ea19646824609834230f212bcca509a6095a1e3c47b08fa00a401583c689330f8c0d18c3c88db0e945ed427b80b605a613d8495092605a40e7427b82b609ec36484990dbe073a13dc27b02b510c604186c28813153c2bf431789ce0cda102c20508ea11c418b8a92869f01d456343178c120e5c1a78317086212b42044431872e0d3c2188491040a0c5c3238475021e1904239846d0e8a299c4a18aef15c2167422d82bf11022bb4658862104e2287a3a2c205155511b61cb834f08120c5a218c68308c21222204c1411d82122c40286310b750e4607b8018869f11bc23a8a95040b0c5c26a82050c9a1d5c7ed83970e8a11b4218864f08de0e443ca885b097e0d3c36d808f08111e561028431062e1a1c34085ba8eaf23d43a2c2050d061a34344877b062d0be60a182f888db11c42378ab1062e13541028683072e1a343279005144e1b6a218c43108da2aa2310c6211f7629da218c3170b1a0814325864d08e611bc3a2843102421d5c3ca840515ea253c22c8ced07ce0c8c65147958eae081432583170b1a1d1421881210c9a11cc237840515a91d5e10283970c960c5c2c687450862045c2454745840a0c5c318874508d5115e25284568e8b081418b8631094a12cc346854288db081418b858d0c9a3caa102c8eb040a0fbe2378aa087131eac1c890430c1e12fc1a786db02560e2433443df8c1e12fc1a78432840b0e5c65c8204847311cc49d42058472175c102831708e611bc1ef83ef129e11cc2378b0708da116c589877b0aa64214217c4d50b750fbe23583df840a0c5c1cb842f0c6e11c4237847315fe182c1f78ad5129e116464183df207a1d121efcc8308e211bc2398aff0c160f7c21582b10e8b291415c8c0914dd10be31c831687df3b6c2c6842e85e703e430b82b085330a6417d423991d611cc102846f129e2bec18b85b505262c1c22d823905e60afc17d8a6e85e708144758afb08de11cc4a783170b6a2c1c22d823908d6320a11cc47308de0c5c2da8b070b3a191c089810f0c820adc11c8621097a1e9c3d48a230d7a1c5c08282f305a229ba179c073021e1904239846f18360bcc051826f11de26ec0478fa28717139c1a54205871611c42378ab1040a046c685438b840a046c1cb8ec1040a04ac236831707164214237839707de0e241c6830f10b618248214409950e237c1d48ab8871319541fe838887df04ac093846d072e19a41f7830d066611bc42d86090c1d0fbe204842907190e2e10281270cba0e2c20343b1895212ec2dd43ad89a216ea102c317040a0eb432e83b10b1a3caa1d8c65d1fb60c5c1d884d50f550eb6102831708da0e5c36d8393075e0ccc1d643b188e211bc1cb8cb911150eb6187831709aa14a470b4387861e13541d84205862e11b42378397070e1b6c1c9830f069e0ccc3048737075a0ebc25f8f4d02a208141f78c0f17d21d1440881ed184d1d16244841f2022424a1f7c647021e11bc1cb836b10b612442448f3908c2203c41c87c10fb6219c10683ee875f42142c68744875b0e5c1c983330db60d3c187831708da11bc1d7884f097e0eb43a2c58902521012309c1411fd10ebe187858d083e12fc2448872870f0c5c26a8317072e0e1c2c6865d1fb6155c2ad83af097d182626a8316870f19748688405070e1e521d7c553072e0ebc244846121750ebe237885a875b183c33486db0b9a0d3c25f43178c120e5c65c8609062e1a0c34483af08ea184c5474391895a12c41999042862f0c5c304868d0d06289c1cb83af062e0eb43a283910c9e1824344868d0eae0e3419987370a222bdc540475795e20e3419987370a222dc21c8c609062e11d42398757153a193c344868d0d062bb45848ad9075223cc5138390953b1824475c39719711d5e3048745062e0ebc23a8473072e23ac54e85a10eae1224760846102362bbc57886da8eaf0ebc54e85a111d618243a2831708ea11cc346868315de2b6c3ab839115e31cdc7df4a9d88e62a72475c5d70c121d141d78473072e193c2448f3908c22c34578855311d61d5e2eb85a10eae0ea45854fbf87ea0fcc1f48ca3083e327255dc67f1f7d182623a846f0c122a52555c3d90b9a036a304c745062e0ebc236846f072e2aac18888f507b2216c55087ab20860ff4199860f097e0d3c36d812b011e19a446f860915720ea4543460988da11bc3048687157a168455d50438f560e341c9834f024e42c425f4aab88e611bc8218aaa8f2b048409387950869410e3a2839721a2435432e8657070e410c20250d581ae))) (q (q (ReplayFast.packedGroup 6 0x62c5e848b1857641421bec9c9028615fc1db83251342112c4b0837d133d1dd6175804481670bac022813d01661dd450e808f076e030a3bac13d016615ec061830d207110ae4f58207134d02ce329813d15ae00e418680b30e8a28745d080d7212e0062059c0b30ca6193409e830d00ce2c7c08c84b106961d3c2158f2a8287050c186851909ce327c3ba89c90696145c0478745076e12a475086531162430c77b48b1811e228609e80c29033115409a8f8a8287050c1f680448b4713bc2e4834a867f228467a88b0828700e40a183b7193e0cfc1498b4488530dc41b38cce87bf1d3c33480f51e49050e1ef814300890f7e5578ad7061a1a1c4e4857f1d42139c64f834b011e1d142e485291fa604f43be80c3163e168c1ec842908560f7c76588190fee203c0b180069393154c6ec49c790061fac10787f28f1311543c482bf16fa1c3a455c8ab042225a24c7c5250a4e19a21bec0870a9a0df24b1c98f041a258a4ddc7f30f7208343f5430589420c124b7c56311de086445349658baa3f4a4aec23d03d124ee0d686ea924b19fc2fd491b8a4a14ac7bc44b9924a12e448d82bf149112e615c84b891ff1d0c84e88fe91cf085410988e691df232c477898e91ff3acc0ff45b38b5a16cc25f48f99c7a0fa472148eb91f2239a19fc4ef0b920cfa468c28b11d522fe4fa89d7041629a2298c4b30a611e5e3cb88d1117d23ce42382170f7d23be10b8a609173084c10388b891a3082410388d0917f22fc10989dc91d70b4482048b583461baa459c08f01120d62458c8a11b0e065c6d248a183463b0a44fcda50bba369a41fc58d070d03662aa80d89023228c13888a08fdb193432e857e8f57067c1f5c4cd07d51e5631b90aa8f1f1a242e485fa8ec338941fa8e108eaf02341014745811e154c1db86da8def172420246e1874a114c3b946c38baa3bf2298c1d70f6513763c786fe884b137480b435b8a6210941ad46a986fe42ca349c50b207d1a2e25684a50a21199e21288fe850f172c1434295852a410232cc13100ea3182321c0ef057a0412085c449021518860d48eaa80f7017407e836900f5182626785790a8517660f686928b5311ec7ee4585895a129428b458180e6313a290c59704650a9e10c83a3138108c62a08230821b03bc15340b185962f22055c0ab021a02c228fc007163606545ce412182420ac2289c67101e211242c7443b88760d0c1a4876108390aae15c8f7f01de0aaa14bc68b052e3baa27dc64305510a663458298815b020c05642fb8d1e0bea26cc3a71ed9126616a86848287050c14643f98d1e32ca1d8c18d031e349a1c4ca751b710dee2da85f886af20fc41e8018860f0c1c6d78db0860f0d8c1b68dac85b314a41ad41d1840e074213dc5090a1a12fa10fc6f71695086e1b68367198907360e68d5f1aca0d7c6b141cd839a38ec1b18e38839b0db47234169876209120b3c4cd098e39020b2c3e707ea360a0a7c4b10952144a0a5c4b70952150a063c4b5094e150a050ca8315161034540402f82a63aa2016cbe1155e2c8a005c37f193d0016612800b06ae07945b38005175e0084003818b01d22cbc01487ec800b3094005835703ca2d9c6128007175e062c010800518b6055c36886a905da0b94174835720e6323c02e82b705ce0b8c017807701fa32840168c490492087c00382e705c6088c1248bdd141900be5d7800518b630941768021000e062c0b082e705c6028c1088c95005a31241248973141615e40df402d85ca0b9c76b823b07f2326c655858107d24172005cc25000e2ebc0c5800502c20b9432982e70cc20ba4171800b181a41cc0f28c8f16ce0c1c02e8021005a316c17689cd1392257c0ab802f049206fc0518c49192a08ec1fc84ad0bee052a016cb6700423094003818b046a3124016815702ce1b240048ead02c900b65b38021184a001c0c581570d923ab406380a1005a09042c28caa8143001c0108225001a03a4597402f8d9a1bc436886a904360ae403b402d96ce309400382e502560474174895d029e00245aa8ca703762cbc05e809d1165002e6128007175e062c15b82e505ce0ba40e481e900e60144624829f138e092462d82411956132c2c281590d921b7c063800b03990016612800718ee078c6068357000a2cbc014819503ce2d9c2ec827b175d00166128c77000a078c1ab8c0d000e079c5b38baf02d200840c58c8f029a1b7c3648156800b31dc0038161000a08f40df400598ee16a46128007194e065c63b81e306ae30340168c8f029a1b8436f84d90d922ebc0028718805b14840398c25000e329c0cb84df161e0b9409582d9023a0b9c17482e3068241dc606835712ba256c4af8baf0192008438c827b0d921b443658031005e00b436f86a90d2e32240e7851f0142026c0618077072e0dfc09980ef06f62592050c95f115a227c7be853f014213ec4b782710cee3cd453b4169a0ee01cc5d780210a42001c095811d05d230941ab818b02d200c46448c9f07120dfc62d8c95018606ec051889e82d330340038357031605a21c4d07706ae001c17282e70cc20ba464f84e700720dfc19e8c95071212641768c770b52028c458824918923b5c7954499800e0b9c17482e3139222d412480a300a231221c4c49900aa327c1bf90770072139c19e830d000e04ac3338653023a198417484cf0a52) (ReplayFast.packedGroup 6 0x19e43df813b0f7a1eec2378a6f018e0b5c3e887b70553180c09d82df08de03bc60984550eda0f4c381869b04960aa2063c2df02aa05440a98e2b1bca1ad46e9402f805e0a34407815102a63f640fe864f0236031c17f87f2818f203c01788391fb2054c0a881fd02364072017c87b027211bc4078a0b02a2054c0178a9d1562031c7ec81fd0cba1514040901511e62072558c80f005e2a7410c8aa982aa054c6f7829f1bb92a76225885e805f203c43d802f02aa05440a98fd91d1607f432b907f106921e6505815102a63a2c43e402f8272282c10c802f1ee6031c418885110f210fc3f0402f94160adc0178831217a01cc62c487b937e203c505887b051a200422588910a9211d40aa815102a62fbc7ec81fd0f960e7c32e864f0cae0204091811b202a0ad4410883311e63eac42248f385be05540a88153043219ec09b8def1bba36fc35ac2a304a70a9412882530d8d112e0a881531d150a36407815102a63a2c4078a0b17de2a74146839f0f9a0e8443e428d901e054c0a881fd02360624711814f051a2a744078fd90cba40540a9815103fa02045f7844b0f9a211c41182130cfa09bc78080472015112e54e880f17de19e4225821511e5112e0a88e2309ee203c0a981fd01022fbc7808d9b1b7e011c0c68df90896402c35a4a9d901e2fbc0c489bf1416054443d88910f96085c1cf8f011b3636fc71180470322053c1f6902910891ad64df880f14161efc42088450cf204e414986b51095112e4df880f14161f2c3e3844b0f7d0e7e4df880f14162a741cf87ca953b26fc4078a0b07560e8c43d4a758fca0ae44194a6f8f7e1ef415c87b6873f0e7c3e3478d96061e345b14a6982760e7c3b9402f82aa054c15682af0246195c0174a49826e031a511c2bb196d282e04c855f005d26fe4078bef1fb205443a181531d1607f408d864f206525be2a4839f1f0923e60a9810b83d201cc08548ef8c1618f2473c3a51173114c7b948ad82a613ec85a81e890d305446dd44fba0363f9c0a5425989f60962428c0f910a10b360aa8153059a3d4a3f5c7f30fd6200c3f887d30572310a432c677201518fe00b813d0c4e013c81b8fa51fe9189e00b80c11ed2022c7d246258c4e18fc3124231802e08c2430c4e903723d1a225c13b073e1524225485d8ae615ec8424859957a2b744984857899a13146ce4855802e184430a90b690a70fd41f48e7687cb0fcc1f883e51cf121460aa81530c2e0ad241dc13302621efa416c13508a60e9c03a80a88fbb115431147c3a16a42f23cbc797115912d600b8093012e0062253c8ef11ce22e2225c67b17251036267854287f704e41d58c608793112c3a6438987620e22188c20d1e210c367248d66861705b477242a79d6e1dba00bc96f054e005c18590c710b90c2e1858856854f0c3442b40c78a920a9a00bc96f10ae0c3442e80c7002e411c505401792de215c00b830b881a219200bc8550fba031c00b885100fe0fb441d81330d123b4c039843710a6218433d830b10b220b44df8f9510d10c2e4b7885708320d0c23485b506150c3e47c83f507ce394a063c30f018e2172187ca49061b102c42a40c790a2288c534830d018e1a0c4df885906861f0c7698852861b29245118a69094e12d42a18637137e216442a830b86160c3c18883c907ea3a0a185c30b061a0c3c18883fa94d3411c3e14a238fba01d4534846910aa18dc5114a69883226fc3ee8075026210dc416885510d20af4301864314461af42ce87a70c49299e1b38e6294c3399c1f38e5c881b103442a4a4992de215a511c30b062205946bb83e91af50fee73883fb1cd919661d486589197152c10788ca943f0d0c7674103826603c40814a1d834a0faa506c4cd1d3509962e5826487af11cc23883d69417005c03f4121845a09941318655024127d676c831c93bb195432585f693af19fc80149d585a20bea491c4e11c9d0cfe19f8922937f11844df49cd8d621dc41a446b5810a0e8c2a4821709f21ad2416c30f062220b459c8858939316f436249bf861e0c44532464380ea190a4d8c2bd20a125be18683111225258e04c8eba91970e943b947759d3e1d0a101c8d504262932061c0c315ae00e418682030e860264789855f16ae3a7c3ba80568407030c56b80392166080c091811b011a0ba479948b992de26c2455c3671cc11dd606e877484071d0c5dc8202914f18cc31586688eeb0ba409e812f00da3d8221dc411157110ae1bf8a0287bf082410989d2877322e44ea820911950ede3478ee886fb428c1f04197931a08344b0414392c6229a08cc57f09ce3d52061c08f123102ce45589be811f234402280b315ae00e418689c9011e02dc1db8a1d17420cec27780c302322632061c2e30d1e3d8c334862d0185046601c808f076e0cec2778ba1143a0ee405b8397139202cc0a18ad7064a0c3452b8a4f13a6337439e876d02321a0452e8c13123d04660cb853f0187035c09e841b07be0062047c9c9016604f40a1830d0afe3f04329837d011e1d140618067163e20e408c437d9392050c2bf868d1f8202cc557898d1eba36ca059c14301661dd44e483b91fbd02ce059899d040e2782059c42b00721dd44e480b3028615fc1db833b09de2e8406b8a1d016e0e5c09e8ad7061a04ec33e837d040e065c3a7841b0cd203b42ff89e3087627a20cbc007032e)) (q (ReplayFast.packedGroup 6 0x11bc1cf81ef05a600bc17081510fae1f9c2c0829f0542152c1078db70a36093c65e41ef811e07bc29f81f083df07bc456884483e307bc456881703e2082c3f941f18962099413e906d16bd07be0f780c70fa907be0aa8153011e3d4c08282b90d69041604780c70dc204143ea88ad0a7e205c0178823041e239c40d41058dc205540a9808f1ea604143eb81ef115a209a0f7c15502a6023c7a9802f073e20d410788e7105d0416169802f02a207c408281ef1b7504160aa815103e2371c16982a30dc207cc09d808f0a7e1f0c85e809b09f601cc12987d9079a211c08286b908d9094e41e84fb0f8907ce0aa815103e2371c16982a505461b84434867d02a22f94003813b08de023c01782e1041e081c3e190bd073e01cc40187e710ea2e3422981051baa1adc4e488a683e30b4c370813b05ee00bc0f881f308de023c17082a304a614fc33a413b827604e409a87d909f61eda33ac67d0cea19e44238299112d1b8606382d302aa054c0478f53005e0b840a888330fca208407782f70f8613ec1cf88451122310c099867b0a96083c1028dbb03e2094a225c82701de1f621e6c7d908a620f2105c02f0fb2211c41e81350a96082c370439f8a7e023a169c08f05a63c743e142d38dca023c01781eb0a7e0b4c3ec87f3108a211c41e81351016152c37042d3811e054c29f86e5079a00bc0a882d3089604ec15c87e70fbe0e7c3e9854b074a363c6da818d19790b4e37283cd005e07ac0a987e505a60ae46ed46e5879a023c01781530dca21143f282b91bb614fc10788908dcb0f343e1808f217a01cc29f86e50fb2211c41e80ef0cf2114c1d287b08dcb00bc0a8813b08960ae43f387df0a96083c1d28aa9197a02e4834444b811e00bc25481531bb6083c3f3887508a6379c31b8de9110a1cdc1fa8de2879b05540a9808f1ea61f5c419815502a6023c7a9882706f304d40aa8153011e3d4c017853f105e20d422988ca86b30de422a835886f31f8c21e87e486b3112444543418e1a3c2438a82e1010604dc3ce82f184aa0452142c671196e306c3db400d803a00320b4c68d1971023e0b4808e84cb05540a8828504c905a60b4829105e10bde017815502a2054c6ef8ded03da371a178c4a9096e2d7c287854282d305541478168817f081463f408f915a0bdc178835917e242f445687f3068200bc0f5801102a202fc1058209108e1efc3a28841079a36240d08d21011e3b746e783791ba50f36017815303da062c6c840bf915a1fcc25b8151017e20f430484d31afa381a1acc2f106820bdc456802f096e05441ac8207079a052c5f887451b76365405f818f0c1234a470384d3193e3804701835f06f221aa1e6c35905ee00bc1038bf9002205446dd8d95031e015c694435985ee20243f890bd00e619c43fd87d3026640ba178c2f7115a0f3417887d9115a2fc41cf8015096e1f0c0a28e0506b23fa40a542f185ee0bc44568bf085e30f3445687d9079a1fa41e6839f0ce20bc4387879108961f9422887de873f00bc10387d285e305540a882f11eee09b41cf8800889719c41e682f70896188a2c0c3a50fbd112e30187d6879b0bdc456802f17e2219c22583cd022203bc41387f110661b9410384550e1a3c242c0864503ee058c35ac0c71029160635a802e879b22b417b8bf110ce112c1e687150f4e1604372c02f0ce204cc60d8207217a1fc440080732055160641388450c0619bc3ee43cd8d7a22b417b8bf110ce112c0a983cd108a256462743cd8d7a160441984550799160635e86e5005e081c85e858110011b9620e845508ba21ca225c14b208e1f0a20ecc1b0e1e1e4433888b087830e7443b42f7915a00bc0aa815310a20abc15683c10bfe03b408b844b109a2024412888f0fd2081c137813302c61b9417b841d088e21da17bc02f0ec61d9c37687171e223bc417b887f112a3fa444c46e5889620241e08825053a00bc0b188ad109a081c0aa815102a607443728dba889705540a983c1053a22b4017815108961fbc3ff8163103a1f6410390bd10860744372cd851b6a36dc79486e50dbe1be43648241103e3712421c02f040e21440b18151163e36f240fceb10ec9207601788ad02a6112c3f783c10ffe058c42882bf108611240f48851108600bc0a88b1f103a375c6e0820904161efc4238745107a0d0c420481d895212dc2a18467208e42d23ffc817057e1f523f7c7f3057e1f4a225c8ad005e1fbc22581630ffd1fbe0aa8153055e17fc1e08851005e205c40f87ef0faa081c09984491f85112e456844b0fff21443f987ff0fa619c409988f8889722b4428815502a60abc2ff82ad022e192c017844b0fb21f8c103867104de0bc438787910c4610dc21e848d0fc9112e00b815102a605541568123055e195c2ff8851115a00bc25d84a9096e12c42258dd50d6a210c41e854308ce385c6e8834310820ecc36d480f9e523c5c2a346b5840e04cc7e1444b90a211742248870878305540a88153055e0ab432a8ede8743033c131439f84de3d3c410402f901e05440a98c8d005d0bfe43a84530fcd0a367a787ee818f09fc0aa81511e9d020606b896a805f00bc4078a0b137e112c1e0402f901e21ec0178bef073e21e41d0844b0f9900be43d828d101e00bc0aa815102a62fbc7ec8e8b03fa1ee432e85450c9e195c3e680810246046c80a82b51f56) (ReplayFast.packedGroup 6 0xbc6017854b011e0adc6238d5b0d890b563dc808f05ae0b4416587d310120b543f987f118361c5435e82530ff50b5601781eb08950b261788778851b19ec04782b7005e0ea403a8c36851317242fb425582aa054414640cf811e0b5c3e080cf04aa1f841ce87de84ab1f040678255078221fa12ac8950f82033c12a839d109d09563e0802f011e0adc420820d050a1c5416586bd106221ac129c13108ba190a0b2c5bd20f6206a067c0cf04a6158c0a540cf811e0b54017816504a60844067854b011e0adc6ad87d882cb1edc067c02f04a6158c2a582ff02ca1f1c3de86b70fa219b41a081f301de00bc0438475011e0adc0aa815110761efc17a87150e1a2f9c78482dd019e07dc2de825504d61eea0b2c08f05ae0592129c08f0512094c1d082c9059620ca164c08f05920d64168808f0596209a1acc08f056e00bc1068f7308aa114c21f882f10a20b3444742c9811e0adc01787d70ece214416487e90fb20d641068f728743094c3de82ff8596023a129c289011e0adc1d082530f6e1f2c1a087bf1ee6113c3e44253811e0b4435d8139005e020c1d0829d05fe023c15b81510e7a1a6c7bb87150d6602bc02388ad112e094c2bc8f008d371a6c3ec473d8a7e0bfa35dc28910b50e86144802f011e0e84106873d0d760b44422473d811e1b1616887d88d77023c168802f0742083417f853f0d373bd442643a185fe0a2401787c70f9611d404383410f7e081c3dc83a10a7e1f421d0c7bf0f6e03bc09a808f056e00bc170815502a2304c154876d0f7609f41d0869a86830bac3b142ff8fce0a24448808f056e0d0435d88990d8a211c17f8f728d8b0b5404746bb811e0adc22a8f730d890d0635d808e8513023c144887d0d6e0d0435dc2d103e50d0644c87e7011e1aec4468851106a180c07783410d8b0b4442343418f9a1f9c098802f0a9a11d404782b705c205540a88671050a1c543868be70d8a033c2de834104d6208a35dc7cd0fce04c404782b70c02112444a8fc3108d1ade16b808e851314fc144444b911626ec10387be851312dc0a88165051238743dc87f910f60dd63dc802f040e1d8a144c1650fa21edc04782890f7e20ec16587bd0f6e19c43e2829f88ba0a7a0b2c88503122254047802f1162083442082cb104e112c23a802f041a1f64098884d0106023c15b82e10976004400a8151216a0d5c22e8075209e3f147ca86b70d761af40f6866b0e7a1a6c39d87a71a86212c66e80cf06ea189419283eb0b3a25ac7a081649163221425b8151216a22b44588609051e06fa458c189011e05540a88d571b7e37bc6cd802102ae1b24756823d1bf22d7c1248c9f12463862456c08f02a208f40de4897805e020c3f888090fa61fcc3c080750ff5222e01781eb041226ea442c895011e0adc017888b041a22143388c370fb601d4427489585a2023a39fc0750a251ae639f86b8911700bc25b81510fe638743fc820910f5221625b81511c3a20243fc887b8c123c02020c041172d1bfe03a8efa896303e430b82cb1ff9056626581a70dfe416c0ac44a9896212a428b487989d206e428a4503803e419401590790e61140628184930a0121c62758fca8b67138401881ed06623ae45964017802e16ca434c0172011219e00b88f08d27005c3494531802e14c213dc01704f5214e00b8b149087005c81a460f802e183a2b3c0170acd0e4600b83908813005c204483d802e3d82412c017207d208600b90b6903f005c7d3481d802e29e240bc017148d204e00b89548837005c20d480b802e2eea401c017206d200600b8c6e8fff005c81c47ef802e318a2acc0170ab11fae00b8ff88fcb005c7d2454f802e153a3d9c0170f651f8e00b8f148fbb005c5204607802e181a3e1c0171d49006600b8018897f005c25f47b1857e3a3c7dd862484b31c4438686fd0e0609623b5c151067e08f4047420b82a2082c19f4767859a1f5a3b1c08f05a21efa37dc08f05ae031c41246f9800e2f440cd8ba68dcb195c2bf46e18ce2288a35fc3f310a51ae62228a1e859f0b3c7e84513857e144a1d8c18b07610c6e1b3831a88f712b455543af88f60eba35ac0250df519d604a8d248b1f011c5b2451f966e147a2c0c0d32195127e2e2849e8ad3081461a451b840a325a27dc2051679123e1028ce688db081467143fb840a31521e6c20518d10e7e1028c1486f308145e142f7840a2dea169c205198d0a961028cde8547081467542a1802e07ac0178f5e853f0af435f40a9827202a2132c45915f1094e3b58812849f17147f1423f8a1e3e72107cf1319f906661c48d851b260664689420b847e023a0f9c02f03e60834108884683e7276401741f1874e0f220f7c67907f5023e04787da820b0a3c5af408f8f86023c0828683073e07bc85e8f39027612a40a884b10172144414d81bc83df07c40f7839f09f6023c082868302aa054c7a9802f03d642f403981f30fe2271c3f988030fd603bc33d83970b1e10dc24741f382a201540e041f183de041427d808f0d0605540a98f5302a207c40e0891d217907c63f882b90fe507be85e8189020a0e7c047868302a204ec48e87f8827712a42588514820b22b41cf802f020a2114423813b0a96082c3f9883d079a0e942b4828f09ee2d7a082c15502a6023c7a9810514ea07bc15c837883df05540a9808f1ea6041453a867d0276))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc1438a0e8fd3268c4d0840b134d1f9e4bf899b04e227123f1ca87151a24a422a8a871ee629323f0cd951c1634a40d48d951c1634a470184c7003a32d23efc22910b10d7e1b1836d06be3552225c44b1041099e2e782668c2b173c7cf461187fa0d5a15ac2b50c2218523edc06707291f6602a8cd88faf09c44e547d58b92275a3e9c1fb03791f4632e864f0bed1eee27390b086eb0b941ab83750f751f3e41285f28f9b0d7c6bf47cb823a04ac05e46e58c961b923e4c04106791f1e2c5817e8f8b173c1ab47c1807606123dfc00f10791ef62568f4081e703cc46e47bb8c2212fa2d4c5a90ba212fa3dcc1111059185630a84be8f6f183c81045cf8ba6173c25f46359ad217746b5462d8c5a18d41ab40c5823a04ac0624109818a04ac08447b5904a17d23d7ce2d1c620d7c719426182c2001c22582610b6e12fa3d6ce2d1c620d9471a471d8d1e3d8a280cbeb0bba140438e47a98346068469e43e3904a0f8a3c6c67f0bed1dfe31784828edb009426681a313091d9e2bc80c08ec709f45ca473d8d0e330c2bf4725968a17e426a88248df7230c47182711191196e32d84328df3236c1068a528dbb01bc03584788d8b36846fc818b1b911b0e0c9819f1b151b0645b88c9040e229235dcf8f050e139428b41b384de058c0d946b78c1603ea34dc2e510aa0d5a280c6970a0119a606f80e50c410d8e6a98e1106c6383a331c2e701aa04ba2e5c29b0d1205042e580d5050e29c42fd4651827a023409741b383661b7477846438ace3a9a0eec1dd01ea3f1a1e5c5790795188627e807e8c370fc420a45f18d063eca2f4c24101d5108e1fe842108460d5c0208f9a8b1700fc01d812e823f0ba4173811f000d162614885f8856303e415982b11d663f3c59c40498b7601242c4858b0aea15f41ab4049945616ea020c0490081176602488708b7b012442e45b78092263a1bec04906f9165e02488a68a4301242904591809242422abc0491f6913f60249096896f012485144838092421223ec049218911e60248ecc88ef01245ea444b8092165a21fc0490fd500d60248034887b01247a24439809217a21f1c0490fc50f060248ec687430124765437580923bba1acc0490f590d5e0248668825f012409741ab84da2d6c0d5880c868319ac7cb42ff82660ae48678f5885e320942fb426b8092010419d422992a608a20dac4ad0b2209ac0da8f8c85ab00dc0dc8f88859312b42528514823f28540b189ea809301242f8811e851b00740c78b00850b13a428a4105820a24da13cc2750e4909960078056845308a44a0843d127908a621f845515bd0126024847904ca08a42278aca845324f421c893880932ed4024847708fa08a41b08365064221b2114c04908ee11f41908c9306d61b02024c2c90cc619442bf828508fa11e4146835500920c846494049850a11f423c828d06aa30c416483e304f2158c23b8371098a2ddc1de809b01722cec00f81af09fa1dfc3518049005200ac11442c9850a11f423c828d06aa134c649836b0af23322142c36106ca0a142bc82c8850b0d941b4836107c611dc23e832116d632641de8bb3185202e4599809b050a07946084285803a1c6431086c9050a08a2164c32119310a3625584b70966207a142cead0bb1099623b847904ca251c49f844112a1099623b847917da099456642518b8e171440f424b8a7a1024283881e83e71974327855b0aae072e00a85f682cb09d427c878c822b2d3c37c4105922a247a067c45107a500562db85af097d0046106821312d10036006802f011e054400882d10596209c063801510290046006808f05a200443ec802f011e054406387d5002b08f40e84011a16a05940e58115011e0b44082800d005e08240418011002a05441ab807504a63c340674165822a023c1688105001a00bc10482b702ca180c7e1843708ba1154006876b0d6e12dc0a588730c1215dc2444165801a42d4017811504121adc0a8887700ea353c0b186fa822b1adc0068189011e0adc1ba87d10ec60b2c33882850f7a1edc387879102c9033e6a28f911a9d0036047800d019e0b5c3e84105826e04c43ec40cf801a07cc017808305aa033c04782b705c2055416582d7039620dc3f4813701de0a3444c8553020a15a43fa889b0cee32dc38a81150df6092c138828f1bd5092e0a8824b04a20a3c6dc428d851a21da0f9c02f041a072e04782d105ae2132006c2d5001a00bc0e5820d019e023c16882cb03e6209c2a981050fea212c33587d90262004400a8357044b117485f41cb8c36023c3db87c508ba1d8c165814b0ce21ef44d887a90e2e3a3c1368b5f0a1e1f3c06382710f75003600687c082cb26c422e87c4801b0b5417f808f056e004400a800d02ca0b4416587df06ae20bc09886031f8610dc22a87af10e5059606782ff001a154c3fa808f10c60b44165866b0fb620e4415807508ba3a42006c02f0106023c15b8155002200540a882f10f6a21d416882cb0a9619b43ef8357105e04c47bf860301de0aac0e587150e1a1c5c3598f090e061e74610816508e608141bc886f09060034361822510350596301802f05c205540a882dd022a0b240b242f1811e0bc41d482d105961f9c423883500ea11743388e9085e30bc404782b7068200ba17fc2ff020b15e4082434185a21f9c42380750ce230da17fc61b0295) (q (ReplayFast.packedGroup 6 0xafc404482f94a22a9c15f892c8ab313b425c84f905050c1e2f682bf0572290a154c2a9060e20bc2ac483b8b6e103241bc3f507d2395a418c283124d20be1b88d4c886b0e4421a47dd8c520fe43ee45f58cc2194c2fa430d9c920c3441783651ac502360468c8c8d8336541f58e008ab335d41b48e6e893f127c2ac86c08b233e042c8482f9c92357a413c7a308191ed633f87b4902716dc2a147c585ce1f12362cdf31b261b1483a47ef913e41d472085dd1c851f866a28d9706ce36623b3c825124914d647f876683bf14d40ef87d985e627fa3e6c7750e091ece29d85cf0026165a161c1d705851ea62e98f8c8f4712ac25185148f1322fc590476793fe0bcc8394745997e2a1a372c99113720afc48246d5857e289234ec69d1a211b167ab8dfe8d8319fc41d469d87ea0fcc70945ed922e252c15d89208bcf17b42f346759d6a418232dce291bfa17746ff46519b2a3edc7004643933a2a2c27c8a888bab246c7bc80130a8505de0bb88008b3312842558b28811b415401b9053011a0802161c179097d083e55784f3041d05360a6869d058515866fb8d5106ce37ca0b2c21502c90aa61cb82a8836b16640da4231859a08c2298cfd910d1148621e88668953128c298436f88ba0dba225c5d51025081e21e87ee83bb10f43d9418d831a081a048c09103b9034e0698674887b2fbc00643f982c210f21efc473200d0ee60438ccc873315245344135826a1e221b7c2bd1f8906760ce86d486c70d24422894686bf0d7c1b18e1b06ce355a0a1c3b9028509e676881791f9d09ce13c8a0904e629aa1b0c3df0d81021e823808684cf1f843d48d17035e36aa0bec26702a2098a043c53d0a72021c0be80c70b9e3f32183c2a91d0236041b38e7485530d843e6422d8d0e05542b8844a82fb021c09e80d50a7a055429c85cf0a7e0b9c658827f045a207c2a78f8f0c7e05f42bd83570c321e8c00c422f9e8210d2043c087045e0aa403e813d00aa40b440e42a9810e08bc3ec41e1903620dc1b78d5e832712dc2024119936e25e44c840878a7e158408c8f5b09d2021c7ba81e11e5e15541748193045e0aa42be85170a42134412242a982323d6c2b084e919e221843284119810e01f408c85610aea064c11784a91006420a08cc561010e064c15481e7011e15dc2bc853d0a7201f408c864321810aa60c9822f07f233dc1178561010e3cec0f3808f00fa200c41e41cb8cb6269c1e9898c8327021c2b0853903ce08bc0478192810f021c42541938a0a1a1c0e540878ac215e40438766831b001c0c681931739081e3628006810f08bc1fc86e519ee15844308f5b045e0fe442d822f07f2158429c853d0ae215dc37288611eb615e426982070e8a0c1c15b87f712c225d44d689a7131a267c48183990d36021c1548982860f1b0c183885a840f15e429c8206860f0c1c0cf835e8dcb15842bc84d30a7221847ad822f07f21b94103c8b3114106ce10381b283971a4c0e546e5839a216a2b0c86d104e158442e886b045e07940d586e5017620ba114c22910611b96372884090db209c047822f0f8521ae05c81e70ecd217642e884a90c7240c4d682bf131921762b0882703d207640478802904f0b2c2b047c38a721c922b0c8270ac201f411781e7011e1f0c773485b83a2293242cccef1365213606b884d1fc921466fc8df306da3542426c6610b211586413884a89db13b42b0484b845e3362423c98112e209c44c44837903638fa413c82717de3dd42aa87bf03aa0062413c847045e0fe4829833f106e270c4c389af132a241c4bd8671104e0bfa423c539045e1c940a8833f0fed13b627682bf0572262a2b0c90b0ac22402422c45908ba2bf2420cff70565202609986711f7908be147822e8f9719dc17f444d9fde041a117c53f045e15e42268767811e18fa226c0e9045e079c3b3422f8f96079c7f39047089a03a42358a87045e2af449889a708ba20d23e5c44d027a411c0748c81027a1f2c64387c70ff2269a08fc11f134d1136147844c8ff70ae451d444d8a7e11323f9c98d13a6058c502444d8fe615e422647f3889a0a4c254863e88ff27bc0b18a18889b09b4074844d02a2023c3fc82b71f5220243fd8397019e40943f9434988fe407c1a4444d81d20a4c422807d03ca1f0c7ba88411d3e0604858844c908b03a4149813d1f423204045817f10831fe441bc9a1082226aa226c47f140d0d26096844d089e2502153c66f054e0d223e6c8371ce61f322d4c5a906ad20f61c48d931a2a06546c3465182c2001c09e8ff70ca10ec62aa89fa87130e241d881a1033e347a41dc8250f9e18a41ab480d80da0062362cc1f03162e9a361c6c50d86203241cc66300de200a21ec007087920de73a8e731af1063e0c78dba8cb726b44d3845512050496092865a906b36a469d81a91cd1209e22888268bcf179c41a4821810e2ffa183c3071042352241ac5b700290d861b7836106d635ca419c22d1f9920c64de8447120d06ae0d59026905f3c14860482b890616ea413c45d120d208e1b8836d19c11fc64ce87f113c120565418815151516462c890b1097d13d62e884f490430c1c6a5481b9ee2392c1b68d66902b103c543469b904a1a6a0e8c9e1133a0744507480d9b3636fc0c68df88feb242447e827112011e6625084ad0b75194632887988fe3058c50747eb949a) (ReplayFast.packedGroup 6 0x9b401f80b5019e01c43fc40cf931a26a445281f512c102d601f801303ca078c0e0807182c2277c1e280b506be01c411a81de816b23545438a89149a1afc4f0867d065d00fe00980b5019e07bc29590ab078a0a0410087cd1d2a00fa0f7c0b500260ba429581530a82127a067c291016b42a405a801303a614ac0f190ab078a080423584b8818b1fe447f87ad06be267205ac28f002603140fd80b4818b1fe444340b5851e004c0fc83c50a82054c35d8201007e3a5475f83930f9a27fc516825d09e6097c3db82c2807f1d846a087ac802709b44ae81e7011e07bc01f80c5002611ac2f382ad15022a8455183a5019d004e0f7803f0a82004c2ea80b50f661d8c57980bb900e1d141d2909e816b07bc4ae85410baa079c01f8ff71e6e023c13680bb0d7609b405a8761051e011205aca81154229444968a350cfa114c17f403f92ba07bc0f3808f04da0e5c1dd80b51e2602ec3b1803f074e11ac15680cf95022a9c5508a51105e033a01fc26d12ba07bc1cb83bb1e2602ec3b180b503ce14ec0098395163e2db4789803e817707043fc8045134226744c683c9134d00fe1208377017602d41cb808f04da05843b18007072a1f9401f858b2152197c4e88777008a0f9435b890e8f6707043fc8eec874f115c18284d5070e42ec1ca42ad855e0f94156810484032a0455088d9074e08022f3c3050bce1dea100ca511546236410c8d8c83df2574039820103821fe438b89a9134e22940f78960840325740b08007105201fc03090a904fe080235dc6290c5e16c435d47638ec62aba3d6c8a5131a08644d44109a09a04223bbcaaf008a1dda1a2cd951a5200741a247779b2a382c6948e03129200ac5ef43459b2a382c69483451c05085e10b821314b1077678990b303ba255c0fe47478e8e3dbc7104747960a354c1b58d5683070c140c14717854207f236ac2a11d7918d63ff8fa0820b041431a86d5053a0af4082417f94b22b0415f893280772abc0bf89fb00760e52385c03b07251afe74b8a8885fb0bf45d544f5866613d235dc3f91085197e32f886c8c7b299c6b8459789ca165a218c3e10842184421845ab85ce15043d942af8b560aba303c08f0a82181c31e46b795462944496854b1a3510c625b8f4087cb0f9421844b98d6e16ac25c83f107e639fa35bc2af09723a241fa8e7a8c6b1fec52e45ab87e20fcc72e42fb81ae101432682fa8b2336a483a8e588b0b058474f8007080e19342c842ad96da420415644318d7e39f41f38e86855f39ac1fa8e58855b0abc15685951d5d0d8e2a58cbc825b0d8c09642fb8caa19742d442c585c210c2139c6550cba19842d4426b8a521d1a114c5d9097d07162f687e2823306041fc860d02c2001c0c0817f0f8e0fe400786b6809b04640268199810e00343e14119809a1a1c043800d0a0a15c429c881f0d2617dc1628482815b09cc08c404d8a7e06640e289d5010e003411485850ae615ec29e82fb033207144ea80ad010e158c16288111d8a215c135882b0c6a21a444f85dd02ce013469c458585f606640e289d5015a1fb47c78cf7038a021c2d542fb833207144ea8087001a2164114c5390a7a0eb467b41cb90c6072a0a1c91104e224d2056c53f0332212417d8073010e00344ea81c50a7214f40f28e8b02860eb43f387f512ee0874056897b033b0504346848c815b117438581310cde0e9c6098f9520d63404056884701e20bb42c2414383ca3a2c0f38199038a275442482fb010e158c42b8143033a087403f87ad09da3e0c74c8f49045116167c18992815b1ddc38b87710d62306c05642fb8332021c0e289d5109214fc03f806100c611ac0a0866319ee0bea056c95f015a228a135c85d115d06662bc819880830104097826b012600622b3ca0f149a09c454543ad8b9e3e3a0ccc1bd13aa021c4188199099e1aec0cb88508333021c29f8831037a06644ea8073099e079c2c28f550d760eb4272886116820e8430b856690a333dc4284877800a3edc5ce47cb92521f2c51848759be621ce6a883711bf516ae2d588a490a316ac42888d4862f0c5c19e800f012e0b6436d48718b4222a2437c8d5149a08344f0486d870604ba3edc0610fb521ae7db8d4485f7021c2b181e703ca215c17d8e8b032d21a669b8da510d235a404e81671dc1215e6f98db91bfa364c42b8ef28a6b01c429a419d833a372c0f68de090d334dc0148dcc90cf01ac097419d9c7e395469a8dcb098a06721b0c20d04e2256a0cbc361032d159e4d28903131a26b40cb851283271eec25f8567032505de2aa817685070c1c1c78411050521861198244832f065c452485d933208344b648318aaa14c2141c283106115b6859856c90b72d5c090484b939a3fb20c2c0d717c242c40c2484589ce0e52297c1530a5e0052420c08713f920f604383bc90373f94860481182363be2385c811115d0e266d288931c8106660cc883d071233a22d5cd0d1a6637e22d2c477097d09a62e782688adb2c8c19b8bbf09de09a2299c99d114a0e9c4d340fb801e03ec2c5452f8a5e14cc1e04559899e275c2e3851489e316ac24b85a4880715b4781870a88033b2474f8401080613c467841e183c2206c71d44b989da12e42ac84f9106320c451782bd14f917b65468a4d057e24a2183c3070bda29b415e8a2882cb2a3c55289a1154629442a481649013))) (q (q (ReplayFast.packedGroup 6 0xb6016808d010e013c02a813b0c7d01f655089e5142206cc528404f811a04f40568293005a021c147814f016d01167f78100805b00b409e808d060e013c0f5802f0fca3c7a016c69b060e00b404680550bf2082c31f402d86420c1c02a869b20460a1c027808d005a082c00c807d01be11e411d841b01ea01bc1318cf7039a022a016c30700aa1a6c0439023050e013c04680df008a00b465880c704c23d043f2841b03f60b5435089a085ab0f942d5846883f7073418781fb0711098e13187a91f3d011618380550d36021c811804519ee1b12045ca4d1516022c3e542878b221ffa118c9a114a227940fd8aa10366284205bc08d0c4d02b680680ea811b02343298661027a021c05680b700aa14643d182310bde13440a48fe5031a1fa43ca848c8463015404385190ca6198480c85f6815b023417382e905c604f404380b700aa1a6c83180ad050e08c4190800484630fd41184287a0c6194c08a888704ab42b4246423185ce0b8c67b8c74816f023409e81290d3603aa046c087060e01540468519059204ec118838b016d08c606b865f0ded02de18380b70d3616040438055011a04ec00c87a30592146405c823109a217942f5904906ae16d40ec86191c4e195c0ef90c683b30b2c0ec81e884630c1c02a8087011a146434d85810276006416487d113ba200416a82871a5e218416b8826811b1a6c09e808d060e02dc3a782550462015406180b90b020e5c043880120462abc19f85d90596090c16b85f90cb617544e289991212262422d841c84ab0c1c05b80550d36160409e808d01ae25ac3a782af030a3f94489833f0b9a18f41f0408d860e02dc05c869b0b02037c23c85d9046e0954190808c84ab015412a8c4d04c601b432e85d30daa3e32046c69b0b020c1c05c80b708f2176416b8243011a0cf22ecc08f101a07a2046c0550b0210f4046433d8d3617e418380df204601540439053015a0cfc3fb830708360f7423483e4811b00640ea808c845f08bc23443078d3620442c08087060e176409d833c8c6b209481d45d98d361604408830719b21f942c8c76b0fed0cf63f28634860f3e8c81687e4855f412c86689128507176419e412d85060c1c096859085070a0c15746a1954a09d452845d583f626444b38905136a1b942ea40ad8a3207ec05687891bf91a6e043833883f707ec4d0465f88360f8232bc087077518f602a87fd0835187e5288a1104e22a9230acac314ba09c450d460b812a01c212ac04f0032054402a8247067e095440145e7810e004a07ac0f5100517562a586a082c723144608163115d173e4358d528b6f208c5c1836b16f108a62db822883ff3c6c3e081fe81130474044458b89aa20aa2adc7611b1914d63dc84d88a171b4c38c44f987f2061a100c66b0c3d02f609b8f7b014d028e0738200813f02f4051809e89eb055430a44ed82ea055225dc53b07c512e615e8a3c87bf142c1ef44a98ab613d224fc43d0951110e006808711211106006808710bd08be307822e886312ec00c43df8d0e1a6a130c13d107105560aa82608563185c158404989a20122166c2cd108509e616f83de814b09e459140a3814a028c68742d98d061184477426b84d6219c16c42738c9a09ca1e4ce4d0bc2178c74240d581aa173c40b43a78f2e196a1d2c12b0cca1b6a01dce9f12c600ea04fcd2d013e356207dc16f01f50d8e0b78800867720040c343398642004a105c20b0fed01a6034839486072354526821915110ab62d082ac858712d41c942ad9c2a0fac6ce42818a6a07a212ec1d50e2d08c601c8f9a83f72a8c27c8aa483eb2c7c0f4401381d2004a0dbc1b70509077678981dc812b28b404a8099067107760ee90b3094233ea0f7c2e50a3e13b20e0c6830be2182c08e8476831f06540c58d1882cb3654694818f03e90516314862f0aad046600283eb01950426002851f07d62e72009d019002503ee0fd880080270a2c00940c58d7e3a4c1d483a511bd02f67108d81013a34fa045c08b12522a042218a848117022c54f84471259022e2208459125d022609485e88027090411e90a901160c14009804504da0a4c13f81810ff208c44c689a9120626ac4d688631fc21b02009c013018a02240f28c8d01160c140a08f79021219747f286571e26115c8548f41052608d43cd810502ca20dc530408ba152031404481e500e6004c0a085410d061754022829304fe04643fc8231131a26a448189ab134219cc22c8e91046a3d4c4c14089818a004c0a081ef017a426404590a9008a0224182814506761fe443183448113004c0628141017a022464381ef046a3d0c18140c584da031407d81c10ff21e5c452899d131a26a44b0813707520d8a0c1c1830bba35bc4558e5a84631fc43218dc2842f12dc21840fb818a004c0a0828f04fe060418286830231031607d80c503ca1c5a062c0fb215207a40ea80c481f70ba40098217215209fc74f80b501f607a41a281d3020903ee00980c105d2023c0a081e903aa17c407d8018842f0504100c0e10c4107e611a82f2818b1d0c1df80c4830718f472e4145828a02f4045818283eb380470683f50d8107be0a28c8083bf121440940cf8e861d5c1df40c184620b3a05ac7ad042e238410a88c880e33c4c4ff8962807f2944551821911b1004e00981e5007e030484d8fa0807f004c0f281e30392) (ReplayFast.packedGroup 6 0xfe4746418d923e061e106890c82c727fc0fa41259fd62114288411d805219a2044cbf317f623aa014c1e700520c84044807300a20c1a08ac51f01d20632044c0870cca194c01e857f0112053c79e800681131994329803d0afe021c0148073029e045433286530afe0e5c043800705ca0b9c33082e905c617cc5a8898902c625b44cc885d0106307c3c0853f0fcd00a6016802901120166132807e805309040038161037e2c5c029802d001a0c8c002818900e6032c50686cf0e0208ec3328653023a00a42468059024a421c00c4125805a001c330818680b30474329848d005a063c092805920ae0f0c64f89130365063e016821c80b319940958661024a0e5482b8f2b071500a62688b17005a0c8c002818900e6032c50686cf0e021b24393823b000e08740c7807f00b218dc01483bf0a8642b423483770a3a175c20c834d18ca089c628418f805a001c332812b0ca6198465c86db030f327c7f28a070366175c74a8c53044e319a0c0c1750759051626a823502890556016800d087e2072094c1550489049e1c883e08147195432683f901450466494810994620ae452640db805a0f1201ec03d005215e42bb8571099e021c0068539049612dc17d81b30079027e5ab8705030101ae0b4846a807b00a42bc85770ae2133c043800d0a7200f432a806b09ce207c30784b71e560c5a035c06b05a215dc7b1406b813e00a429c803d0a7e134c2bc85770ae2133c043800d030e042403581e501b60e4c1c69087024e2c7c1ad81930c2e183c28281051c0e3804704836b1029036e03989fd1dfe38447038d9b1bba386c449836501b62af447289ad1536297433e874d010a069405440db81b6295c52788c9027219bc42540db8576203a035c4d3005214e401e809f030e042429f85790aee15c42678087001a01ac4fe80db1c0e2a3452682bb14620f7c426881480d700a42bc85770ae2133c043800d00d5042629c853f005215e42bb8571099e021c00682b703c6079c084806b87260e3408d812700d609ac0c9835b0c1e1d1c2828814821317fc4fe8d571b3638446ee84cd00b6036c5468a871032082a06dc35f0cce1d1a04fc3b70af205a404381970e0a27f404381970af205a40148539007a14fc2b884cf01b61414116809f097a078c0ff40db832e3d44298409f8af2133c043800d0a0a2154307810508d61f7c732409591c6236c20788de807b15dc2678087001a0e8423b86930a2d00a604380290af215dc08e8ec102560ba41718571007a0e4c4fe8197186500f604a8029071600f204ac53f010e00a42bc8577023a3b0409486610ae200343dd8405103e0ebc1ec84d308c6063c6198c3b0d3a120455040298af215dc29f8029023a3b041908005178206241f583f108d63382014c53f010e0034283881f0a1e06242bc8577023a3b04094812b0cc20ba4171857113fa0e4c1d284d3000a00a41c58039080a0f6442984630b6e21bc43b4029800a001c17482e3005221bc1b6811901960fd418a8a07075e0a345a34029800a001c5928b9d00521334600403d89ce133c28b85790aee15c4043800d103e14fc29c803d155e134c026826d012a0cdc18b860f14c611f404f409584da133c28b8965012a027e171811d000e147c3f981971d821fc445289a703e2042204ac5ef0b8a133c0068439096e064c30780db2022049c36d8b1f08ce0f945508aa711b22a04228809e807b0ba401e8095096e1002193c02d12310c1e009824485b707940ee42d5806e015a164c41f13fd0a0e2d48282850f180c15e881884f319fc3ee87b484df16b413d40a7826e029a133c47308e22b4a131c02117ea30b2130c087029d097e31b858a846b1a0426886290a6e15c43bf85a4807b1d0c01e404f809e3c02118c48b091a1a341df4217907a0eea105c023064e3f520fdc52b03c6181c2a1407780421a9c03b41f99d3a38fc1f38e5080af00b402b41ef899e0f8c83641cd8afa15d410b41cb871a0e4c093826a8367143c50381878af205a20c1c23d03f106065ca870b030d059654488d5074629fa0a7c181007700ec0c1832103ce053c120800702c20b8c14780e903de063c0b241838642053c01d828f047a060a0c7c2e905c6065a0c1c00702c20b941fb81e904ca07243fc812c807700ec0c0c5792031053e29f8012807703a401d41498666101a09ec9f1041a239209dc6f913cd00ee120803a825b26744c18903114a0dbc4d6411f8af63d22080c937011624a2079c2df05b6281205bc4a90c1d02b646b88c71192239407988d48147097c0c0403b814608f400683390a7e15ec2b985390a7a07a43e780ad0ff2062405b83bd05161cdc11a823d08d609fc01d87d9025902de00687cf1e921fe41d990b32062158c11a823d001a213423490a705e604141a2821304cd02b60569031067214fc1d9853d0e6e0a3c05b40f591920afc47240b79d6608f443189ab03062672056c28b072e0ce429f828f04da072a046c60304f1022e22e8445125d01f626b801280ab24d452d8ab50a262b0a016c13d010e023401686531d82022c27b8307008e015426982c90a32001434d905f09a205240408f410fd2001c17382e905c6047c3f9807d08160f9c509826f18d5022e046813d005a194c7608087060e011c02a869b20c6221c00382e705d20b8c08f847f082208c2027c18f1a45)) (q (ReplayFast.packedGroup 6 0xc84003802900a2022460f819b019600140118029000e01440448c1f03362e740ae86cb0d2e13fa044c5e7005213dc332865303b2004a028c2e905c602a2014c00505ca0ba409a808900a200a45c4836701923352028c051005200b40448135000a0b94095866105d207a40fb90730a56133c01e842904361e541e283bf20760492028c13500a2087c01e8306819341cc0f44089826a089408c8089183200a45c482e905ca41cc66a8c8505c604545e880c90212098a08cc13518460b941718118844b072409a802903d1022617482e3005a00f4044416b80a6006209ac1350486194c330823d007a133c2cc85f70a2104d61218bd11a0e08dc62b8c3f000e058417382e905c6062c11e81bf18e217d4124897d05ae25cc4bf802d026a21c2065c00709be0014028821f019600940ae80290d922e3c5ae8ead049205aa10fc029043d083e200820e832b00ac27081951701085609987a083ef00f400941db810e23520e8c54b03ed05ae12d800902d5065e0cb802d20ae423c21081d10236121c1e282170aa618441ca41d181ae13f40904197890a18c4235418d807a1c9206ac4c50b3d031e06380d4830f00a41ac417385d602a20a4c5d1029104f60498e2680fb14f403e413b82a2161209ac27506c10486016807e81eb0ea41ce8a96815300b405440d994f6071a054c00d13be065c0e8813b0152061c44e80a98276277c0548681027a21bc0cb803d031a166c796867701b20afc14790a9008e0c8429a86fb026a10442ce87ee81b3277c0cb85390a7a003406a40a9827603d4106890d13be065c06c81eb072e06342cd8f2d0cee14fc01e814f10de27c40e3845300ea0afc02380a90222136207ac0f5118e277c0cb80d903d60e5c09d818d0b36227429f828711c903d64ef819701b207ac1cb889d0a7e04ec0c6859b0596065c00688e501ea11541e9826d0df61d440908173003106360c6889d031a061c09d418d93be065c06c868d03d60ecc1cb813b031a076c106853f13e1076e4ef819701b21a340f583970766063429f88e4831b21bc09d818d03b622dc46b86b911b9076e22e82bf041a278c3af89e8827723244ef819703b6036409d81eb0d1a295c796853f14ba19ac4e98083007a21bc10a81c7008e20b448f41eb807a15fa09dc9df027614fc52e413b872e076c79689d305c2065c4ef866b03d6295c0c683b310de295452784710c0211142a686051f0e1d0451281c50c9228142df827d1e1604ea0f5c1db1e5a19ac0cb89d31192020c4ef891f007a053c43781c7008e20b20ecc03b0afd063643781d9056e0b2c0c688c9123e289422e82530c061af43d381db1e5a0d0452841d9831a277c0cb81d91e5a19ac43788c9042a07ac098891e842b0a3c0cb41eb919203640f58073042a2894817891e842b07945b641eb8d1a07a429e8539007a247c0e4857f037e0dbc1d98a250562185c1fc41db832e277c0ecc00d03a1063600689df032e06340e8c251047d06364ef868d0282123421b85f11e5a0764106818d13ca27c42d081d10f62273c13884b113950766796867713be1a340a0848d086e17c43098197116e236444e88d711ca168423a854d051e1ec437d856d09622f84463879f027507464378f2d0cee04dc10682251219071616f866b0b82192204fc6730cda2b0a025c53f0a82092c526809f03b2012c0ed8285023207141ed81d083b7213c2a0853b0a7e092c526809f03b2012c3b38a89133a085454586430a3209d46fe409f8a7e027c00941d98496293429f8a8903b2092c5268929026614fc544867b05ea1c4c3c381db044e2c0c2a481eb14fd089e16b84f70496213c29f85410a7637c4113899d0c8609e43f542278312027c32841eb872e14fc544884f0a7615142a5856513c20ba41138f1303de078c70541db8266270462186450a8a15244f082cf14fe28c478981c90555076610c802d11a9012e0c4824b02321834697802d00fe012a0e2c24b0182046204fc5410e6d012e2a087370a7e092c5268a8911aa086416b81c50ca2092c29f8a8911aa267414781190182278404f8397009507161258a4d0a7e2a2446a82190b9d012e54489e10a960a3c1258a4d11aa086433d804b02c21e7478487850ad613dc039824b109e04640ec81c7006e0062025c24b009601cc14781c50d0604642a082e50c1a06fc4408556838b0adc1258a4d151a0aec51881bf03d2076c206409f8106092c5268219026e19ec807832f0f16058435980af008e06f2025c28f0496293454488d5043204dc33d8189150e03141e2804b13c2020c2a5900f065e1dcc3c586b3064202bc70883f10631012e1258a4d043237e454381370cf606240f5809f0e8636fc53f8c5912de100c039878b00622cb435983210db23a8c3518f0f0095027e543824b149a08640b68567013e29fc62c8399149203f4494409f82e205b42af809f0b92275c0e2424b85a21c7412588d505a22a2419c8f23018a0a344948f23150e113c540428d9e462a1c33c813917b61dbc3b887910f0e403c4f08fc90d0a28c449489b11519092e168808706720be211aca5707562962116c1bf00ad089e3a184f30e0906c60d885e31e7d082e2128ac483ff1efc02b41f5898e0a320f8c37f14bd06ce20f852d07c20df425286330af6289a05bc0b70b51064e26788cf0a22165c182418f837e) (ReplayFast.packedGroup 6 0x32c2bc802f0a5214ac3d18b7516b206240a9402f802200ac0658579099e00bc005803109ce41b43e881ef0a8500c6008802b0166032c2bc84cf005e2da40058b6f07de18d4267847508e61464288818909b613a45a980310662038c398415380be1ce4071c6d3141a2d32065c01101662da40058b61171600ac0d686eb169900be0a98151005e2d640f68b5280fb19d45f1400b816600ac008800700fa004c08a85390016008c2b985790af6032c5b48b8b116a2d32065c087001a158c0658ca909862ec401081a302ba1b2436587490d2e432464e8251097e136c56740cb822a0dc467f88b51799008e17b846d06e2146a005c0130a7200ac08a8011000e032c17b851b06ce008c169800b083e2ba4152400b810e11c423789ff06aa3c4c2a981eb0d1a1a3c47b828f001502ce00383f50a3602cc065c261002502ce015800700220fd428d80cb022a2da42398c5d01c631e417680b300ea2ec4016819f00761b3437882210ac60f142428301119a178414488d28167001c1fa8bb1000e004401583f518ba2da406580e318f20bb40cf803b0d9e1c0438480b30582168414e8277048e056c64e8ed70489056e1f4800681c7146c08a8437040a191c32082b703c618ec5d88c0f0042067c01d86c90e4e017c64883730a5206cc39d8609193a1e9465485830c46065a065c00707ea104a05fc6d300762ec2059c2ed058d00ee265819f185900ae0038b9f0642309c01586d10e460fd42ed402b8642151c6134011800e07940158569180e2e7c00880b9164e00743b286c90d2a1c9c02f8c2f03e20c54615401180562e7c00381e70ad207946038011064200ec1e28c271882151c26786c90e4e017c6178b1f05b2289a015c1e700220794239846f005a0c8400980bf073e0de428d83cd0a8e067c364872700be0b4c2948a5f163e3c4c01588bd052a02ca015c3210026079c79082d90f2e103401540bf8642004c0f383c5077e3c847898797117600ac08e81bd09d241b405bc689051100ae08e81c68023079400380110af200ac6038c4100770c845cf8c27004a1d9436486950e4e017c61781f117c630aa015c1e5002200ac10b8f13022a15ec2bc857300e6043c320847308de079c29e85390a7e00ec5b680b7148a2c1c817894e816f021c00682ab016e183c27987db010e01fa01dc08708e211bc47b89f9041a08245398fad137900ae0088579000e11d42388473076614fc0158ae70982148c571402b8a7e14e429e81e700220ecc08a81e500e611d4087864108e62db40158943147e40bc577402b810e20a42bd8573001a0aac139860f005613cc7f2402b864215e404380e300760132008c0110d1a0c8428d81e5073e001c1bc80250eca1b24393805f05a6032c52f40118642146c0f2839f000e11bc0f3853f06f202fc01287650d921c9c02f82d314be2c7c2a98b6d007a3f041c7400b8022265410489da800f002c5c881e5183a2f5c151800b172231141908cad000e2d2426681a10056283466086c903e21c9c02f8cda80172f5c0ad8cdb000e2d241908cad099a0c640038b4905461aa4215837f1806003c58881f51a11001e0c882a3062e002c684800719b60c846568bd7004a079460e805f188a142c39c41919722001c66d815b864232b41b3815a81c702e40a0807f04a6038c116400b89ce00b42bc83c5079641b40dd85a32075001e5eb831705460c8465686a9001607c46018d091722064400386d10e460c7c2ed431797ae33041518321195a11d423983171a12133c2bc8879180600c427083310e621b4c35a8c44862f33041908cad17c61cac34a87350e36176c1978cdb062e017c5c881e518390cbe1908cad063f0a8c1f883e719f206cc6814319998200ac6224317899a0c6a18ac47508e61c7a0adc115188900ae012847508e60684015815b063e0caa0c5c47508e6062c2d942639e563f940a08689218e098c44040178fa2149400b90ba860f177c8458bd884d709ac1544303826e2f12034c96300d1095e12b853f0b8e1192166ccb105990bee01683be85f312d41ca42e98aa61a340f542078b7216c410342e78cda40ba172c32d00561bd20a2c639011e05120cbc5df078d00160028196836700140d940b7800a02da0aac00502a905160028144832700140c942e3800a1b72141c0050505097e002825e839b00140e641ef800a07ba0e5c005039508a6002822885c300142c542df800a12ea135c00504d50b46002862083bf00140ef42cf800a0bea020c00500810aee002883a856b001429742b1800a18b2155c0050b510a3600287c884f300143bf4263800a108a024c0050091096e00285bc84a7001427e4251800a12da125c00509050926002874e847f001423c4237800a11da01ac0050069089e00283c0825f001409740bb908202ea09ac5390a7a155421e81d31f323a2c0918171097e0dd42c982b4825700f40e341158256045409a82258aaa086a10fc43d01a70b2c0e9809103ba034c00c421b86c614c2101c2a1040d066e59a816d0cba14c209ac02d11a20c0a095c12b005a2344253412b876e021c101899c823320945a2411591a202a2084c0870a7a14e4343803d001a1f3a065c55303d503263fc80e9067d01a6839806881130014268803d0f2a18dc85d83050a4e0f048364051805a0312014c16f0e2d001e2638c2c800b)))) (q (q (ReplayFast.packedGroup 6 0x90410e80051e4e10ca013c0030016009c24780b90239009e003847308de2f8c3968759004e09041e685e3082d009e00580b9023a002a011c031000632a405980310a36000c6548be30e561cd400580110bf9000e00380030b1a00f4004c0090c72008c047880a8013052c18280088047051431482268013202c268906d007612fa001c00100062cfc18a872b0e6a1cc434f82a50016001c0f28c39182e065402f8bf700ba332a001c03d0002001c268800b03ca21e460b8bc717ee062c61c40018002001c004805b000500263a587290002001c1918be3004e32a2001c23b0646312a000c47508e211cc1f3800107a20f3c0018008800311d4239874b0d321ca439083290656124c00040098012125c4fa832a8017002c011802b017e001c31b846a8057002c03d40218dce016a005c02f08ea11c4016800b004223a41a789448043001c0a080210b1a3d0406585f1085d0086003802300160504010846100ee11ec06b80cb122616ec76a85e880432ce4532842d00f21954795400b8056008c00581410be200842a8804081971724131404181ae0524016800d05f2010419a83908043001c2ce86470226043c3208473211e2b2411c8adb167212e47b3400b8056002c1d98023004200bc0038367017e118426a8795215a077c85d8527044e17245de8cd7211e41bc665402b80160ecc0a0802d005e001c82b802b0efa3cac3268254817f0084017836706e2334203cc0070b3a191c23a8113021e19042398ae112862bbc03c8a3e80f711bc5434023800e002c294802309aa18bc2bd85428047002c003807b0702008c47a852909aa02fc31c8629011e0aaa05fc00b000e01ec1c080230a52135423785430c12158c2bd844305c2090408c407b9d66090c0f440238a52002c00384d500460ecc1da90ab001a1a0c31c862904f212fc1fc828080f30af47b3407788ea11cc54840238476001a005c007004211c4239823b07f6002c15280cd017e0f443a986d300f5002e0058023011e001c31b84d50b1a415c03c9067084201dc24740bf87ce008203dc54706f1008e1218006801700841898023001501e601084c5000e00bc371831b05a501de405822680bb13a40a8857908ca41b4294826f081901262bc8087029e06fa015c47108e62534133807511d900860038077005e008401580070b3a191c23a84710226043c320846f15262a54547848508c229fc4958a9b00ea3d9c46b82b7057e3c64527402b800e00ac31b846b000e0c8c31b8385009232a426a84850766077c12f85a301650086017800706462ec400384d50646008402e85630af2096c29c8441195212fc61384c709b62884562405d800e00ac1918ca300ba32441bf82fa80bb004c238846f00ba0da41a387390d5601ec03c8c7903c6303c0ee8c27029a02a41088301157102ce598800708e611bc1208c5d176201f62f1875b129100ae003802b0646322a015c007005601de191851a8057001c018807709a2009c03e8579192214a451387950c5218e4317808f046e20fc1c382fd070209e2013c47508e600ac18a832b17d2009c5984077806232a45f187310da601da03ec72b0e6a1cc4369847508e201741a6849502be2ec203bcca9184e2b145d840318646001a017c007005e0c8c5b4402f805e2e141f8847308de00c430d402f80ee2dbc016800d08e211cc0178b8b098a01f43aa87590e4e1d2439080b316fe0f9c18e800307a102ce17b8007211e163482b83fd0dae10845ba805f16b2135431b82290af64112017c07716de0bdc003847308de1344273802f0eba105420b83e70bae2dfc0e68510805f01dc5b786d30166139c17b800709a20c4c01785170a2a17bc0e6804d056a083a017c6d3005d02ce03b8b6f005a2464017c02f169901de23a847300ee2c6403e87550d2a00ac5f1832b16a62e2c013c0270372015a03ec00708e611bc20a841707ce175c84a8b7e80ef001c00f83150e621a946578b4d034a09045b0405b8b0e03341eb40498af20124206803b8a4e089a018c7590e42176c5a6401180ce0194008402f83122832015c47508e627ca008cc0f00be3242005c1150ad1001e190802b0022001c059800b005e0bdc28d84c900b60b4c2948031091e045401184cf007a064c065840c806300bc059801105ee146c00384c900b60b4c00583cd005611c427b85df022a008c018803b0549016e1b383470e662f2a01dc41f0bf22ad2018d0c90b061d2426e402f807600c400580b3005600bc5d488b518e500be01d802b006202cc01787ab17a500be01d802f005604541b38031001602cc0038475035a177c03e893b177a2edc1bf85f915c900ee018802f001602cc0158007021e19046548c5d098606b42ef8115017e078c5d88c0f004200ec0ac805b0d921b3c24e849b0dbe1e0c0e78f31060e13c4108829f00ed02fe003802b005e002c62e8031195202cc008847508e231e405f8ca3176207a401d81590d9212742c18727193a0b24648805d069902fe238846f0c3a03f405f876908bd00c60158579099e002c01880e3119e14442748543019e126405440e3806215e4267800b0a86032e239846f0cfe0a242fb8825011e00348578888806300ac017800b000e14a4295803118ba3244607805f017e1ce2018c579005602cc3d18189022a14a4017836707d62ef2017c01116d2) (q (ReplayFast.packedGroup 6 0x37cc7208d9f02ce068c105411b8af2158c1bf80f581ea0dc46a38d511ac21db46b440f59bf6368c722876d1ca902761e28e41028e027426a8e430bf217740658df2813b14a47a5854280c30efc08f821680370c340f08d5f1a62006c09080f50ae637cc04e811b211a018410b41219abe34c400d830d0a52078404d88b30772046e6988e4106ee0dfc71b82e5035e37ca07acd311c820efc07a87310da625246cf40f586ee0dfc1968e3681b71834697816a819b00b41df8fae80f700b4006807a817f1bec03a8143123d0046074802d1812004405f801101d2095c2fc40bf80ae00dc28c80c91356196c05f87968023015c01b86370b6a3d2c28c8010818f19ec04180cc8187021413a8864816f0a4c12b837a814b093c101408f99763a3a03bc29b0fa9001e147800680d703d40b24007800e0ce2032c573009d009e2bd804e800f00b40a78065000e1fb439e802700ee05a40438533009e030c40d40278a7a1cdc1db853d0a7214fc043804d004e15fc0098811072601ac0548ebd1f3207240d5812c804f01340138cb1076101ae34680bb009d001e016814f0a7e01ac003401786963c9c1464013955e3a7c5ab80a51d910026016800d002606ec00484cf09c6005c7f5400980a2002400981bb099e00b4006808f0a761a0c0f782f1038213940c982b1091a12240b1811b024a0efa047c0510012004c0dd84cf005a10341828457144e023c0a0903b0b4602dc0068f65100a0efc1ca8123045d014600280c707da004c06381b9005a0034028825d093e09ec029843080a3036c02880a9009d031e06d80510026013c0dd81b9024e134c01684cf03260aa4063806313bd031e24c80c68027134c0098120824f00b4062811501b6013a090c5190f46156420640cd819a301208ec127025d0466147828b0169045e0d389aa8227117437f402f9e4e2044017410f894a12cc2568cf10275042622e8e8f057e3fc2070c0e1106500ae275802a820300b400640fd8a820b7a073c4f307f215ec1c940e587fe1ef44cb40e384960e1a04fc9a9114a240c4ce809f0cb22582070c5d30599035e1df804e81ab0f1402740cf86020edc1e240cd8a961ab43598f090f1607447fd856e818f289c15440b39e160b2c42d406f896a006403786da80f70b8c00c406f80de04ba018c039006100ce06b8033080d013e1908d8d06421d8470883e71c3e423c2c683f11c42013c31b909304821e3c235404f809e387c03d83e709a6384203dc04f1c3e366c0328df900f638942c184cb0bc2169c3c984d30e46176c708407b9b3601946fc804f1c3e134411d8def018e38440598e1909ce2874695838b0efa01ea063c4d10e6d019619081f6809f01947108d9b099e00f406382411c4a0fcc0748737036e013c70840c789a601947108e1107e200f42678d9b07d6062414286c280cb0194190855a809f013c1f540658b1a424c01e806481670c2478385da800f0ce4190828b048208f485c80e701c203a40168563007a0b4400380b3020a060c13585ec8167396469d8e6b1cd220d4280405f8a82017c06680b3037e18ec3198637018e04a2066c6330c5618dc3e8847c818f149406340cb91c62afc10c8a5a817f03a40ff8555005a193c77580b48013002434585ad08ad022e045906c817313a4059c03d20d9023e25584a300f5022e7d885188113022446b88dd11ca22741a182bf07a902261ce892b15261cfc54d407f80fe04042248447151901fe542808b156d01f626781c680f700f42884079807a155429c8087001a1a1c0ec818c80ef0b540644067878a0c0405a40658c6e17ac2f282ba80c7097447f4061860202a202fc02d001a1284255818080bb01d408a405b88ba113460d404185f6220201dc075060500ce016800d1e0a00e41328018806300cc1ca402f8282198a015c385066d009e043800d0a9d000600081c4804b0004162402180021b1a00fc00105b90076000877880230324443400b9fae0352003c349157a24c422d8aa0800700f40cc8003021213543438087001a17bc2d784088007021c0068539029e0632000c0010016000c00380e501ce00c40088bb11662317439c801d034a1b4c0ab40078242002a001c001005a002c03f800b000e018403182490476423c1918011193a008462540018016001c000858d1e82000c0a0801f000e05042c68f41005a003400c82411e0a055401c82ae803f018403182488007002c003802d001a415c00f823b0006045c09f824305e6009400c806700ca009c39c86e90da6151c5d18bad177a2e945cd402780160194033800708de009c1c786371ed5009e63e805f18150096414800a803f002c03081208007002c016800300c601fa001c0070b1a09247a04001800200940018007003e33cc01383f1011233b2013c47308de2bac2ed401f88e611bc1f38026800311cc2378bc707ce000458e801f004f105423884730eaa1d643a48721079e125c18e400180022edc005802d0072061c011c00d0031000e001800b000b00b408e4003800e000c59f83e7163a176c38d874900b608ec5954003898a11cc237801f21a6001c239846f07ce09045e3807d18d9000623980010006008c0138005167e33cc28181a9178d001600180270046001c002848f09f6131400f81b104820f32002c325000e16347a08fe50caa00b482b80270016) (ReplayFast.packedGroup 6 0xb0a005c001072e05a2001c131026e247a000c53f0002154c0098003072a025c04980870045000e00c800b0006012401b807a8017001c09580038a5200642bd8013010e003400080030aa614f44268007031a0ecc2bc807b006e03248604003800e0c8402680190af206ac0008019002a001c2948087001a06341c183b30af615e42a988a5135a26744d389ab0272114432d859d01c60a9c2ff80e68003000400a802700ca013c2bc8007025606ac00a85390a7e021c006818d13560b8432d4001803215e419080130ac6001c0148189002a000c0008df31bfa364c6fa800b1419000600c8007042e0c04014803d007e00542bc81bf006e06242bd85730642011c29c853d0a7e021c00080430c2a1bec27c85ff0c2e01fc05f805501561abc3c882010bbe0ab2021c087001a037c031400182c2003400080430df602b43e281750c1d010e0218083010a278a000c015149e296c52e89d3144a19ac3018f110a9a208437680010b7e28142258a528087005409b80af0d5a1ac4784871300861b844f88f111535010e5198311139d00fe00a80190af2001c01481bf02c2085c180857b008e14fc0ed8a7f151a29340428137015e1ab43588f090e260c4437089e1026a28c201ec573043500a604382651406001c29c800d031a006402c85790642005401487e1095e15842f18116805300540038539010e00340c68019042e0c0402381db133a29fc54580c31499006600a804e802700f40038013037e00f400980190fda021c006800709e6010c5ab90b3103e154c0e3833b1f7203740da8ec8803315ec2b985390a7a021c006801909e6010c5ab881f0506165416740198092004e19380070a7a14e40098321009900560168015076e001c00a80a9013a006474581c903a600a401f80c9025900fe01e8014805314fc00a4019803200540548555007a14fc03c8161001a1a347f985390a7a42cc426803f0052429a01fc17909e900a600a809d19ee014c01488e5113a023c46d4029842604dc4d58863134632ec53b40198152005403c809d001a00a40288019007e430200cce9f0031014e00a809d12ea084c461405182ee005201fc213012900a603c800d14b6295c0148177140900a61238e9f214a00660c2810f02f6207a00ac00d003200a446880a9016a232401f8a05002a032c3398119043e289408d813101de014c52b823500a20a1c0b78a5d05ae02e48548023030e03ec0f440538152087c512805302e2086c32e85450abe293c0668c7b010a29740468a5280a709740b581bc80a301f40df401591a202d414888d100320174512803f140a23240548029023604c40778051002a07747898081149e294c042854906f62974336808c802b234405a80a900a605c402881d7001a0052028c8d1016a02a428680a500a1017646880a9043e02d2029c8d1016a400446880b50522019a01fc8d1015202d40b6830b04fa019a014c01911a2296200fc55f04350066175811b00a6006410c80291582007c07a8671026e3e5422d803e80a7017400c402980320bac08d805d05d6006400f80f5023603bc16b82190052014c0f4804b039201c455984470e0e3e4a038c01904320bac08d801f01ea03bc01482d700a6012c0038d5d05de136455c84611ada116401f405385d6006410c80b500a62acc03882eb0236006405a8173016203f2038c2d7052216d41bd82d900a1014e17582d70032086400f80f5005205cc20c800700960b6c1908b1f00a601c417782fb0f5d014e1758019003e03d408d80ef043200a405a817300960b6c26c807101fa02c40208ab880530ae4499401f803208641758173012203040bf4019822a05cc17580b5043e231c147819b01a6238408d801900e60b9c47280fd046616c42c9878d003d006608a817305d602d410f88c70336238400c8f1303d2235c1df82d707362394143860308ba237c40488810df5006617580b5051e05cc00681d50052006200ac0150b1100a6029821b0fa600a2069c1331139007e17580cb016a05cc00680d3003e03d409b821920b2046c15c80ef14ee1c5435e805d01fd007e17588c30df62274006817305d602d406988c701961704850813305720bfc53b84370e1a086c2a2864f0aba007c47282d70a42181a07ec2d7051e0914150820681630bac065821902e602d40cd8a170b82416409b820d0426088c06082d7051e03d407782b914ee1c4438682590dfa1c0c068822b021a1cbc0e481dd1c5d024610c8173012202c4559409185961064175811b043205cc7ff8a9703a604dc048810b0566048c75e835d01f9042e0e9860d158219c408540fd822a0efc0358e5e81eb289410c8a36813b234411280a88117289451c82711401018e00385390a7a05f4276826880a300f40288063052e02a401e805100c61424003800d0116220c07e408b807a133c82290bb0da901f601e8067801206f2031c007011501862fc80c903fa0e9c4d5401b803600b40068061061a14a40f0887500fa019c1e283bf0a860c041c083830d0602a475e806302e2038c0fd406780c204ac00dc02d00c20c3429481e110ea027400d80670ac6013435480f4813b15e430484990169018601681e1013a018208dc933113a086448f409d823607841868009013a0e0443983c5028e02d410d80a882370784186837f0ac615e408d8d5f1c6e))) (q (q (ReplayFast.packedGroup 5 0x157c84440138002004a005c00b007e0e6c00e402d805a0182026c10102d5012e080811c809300b404f4047805a033a021c10100dd00fe0168164807b00b4118403b820210d2019c101058500a608084b4804f04040f94025820209ea011c1011039008601688fa803f00b446c401d805a235a006c00d07da004c0068881072e24cc01688e1002a29640108ac1003e306c00e87148043004c499802d11c204c40068881072e431c0a08021002a11840668a89156601d40788023155a009c2e58a1701a2009430589ec804f02dc00640238b9201dc0194013805a0314009400d9266008c0068a58804700841808abf08762a8a010c28b05262964499800d801a2a2200fc2b7053205fa00ec1131511004e016801501a9003601682eb002a003455c80c51172114c15c817f0e9a28dc0708002801b428401688e100ea0bac00a800d003a0ae40bf8a3701c2000c18180830025007600690a1005a238403a8015186e317c009c9ed010a007454b400d957e00b4470807502660bac00a800d00d61e84009801d0e2a26a44f686b30106029c023828f0de6347200ec02d11c201d48508015154611647488fff146d004e01688e10282428455f82eb031209d40098099003e0444076801d0cc61dd200fc02d11c201d4099801502122b0455184591d22030451b401d802a1c1454483970075004e55f8a590266005413a87a10e221bf40c48519214203240b08aaf0026028c7f28aad0b8609fc50b401394b209d401688e1002600b447089ed0106296400a858f0179004e03a8a88801b00b48098013001a238a009c003202619dc01680150026239444e88d5057e306c099845d0e1e1e4400088e10c46189432285df1495004e00e8013072e10dc85c401d92520ea4000893280270504016839704da005400981050bda12c44fb80b303960222009c1370cee005417a87150d7a041c03a81031eb22a142588a30801b2a2c5618935072e2dcc1ce8abf05d22a62005c09b00d5000e01686fb0006002c2b383a900024162005c003028600740098003005a1bec67b826d002a159c05f853f20b24284748808b0182002c063800c803b000c0a1856708b2187a009c02d0006185400a8143057e159c05f805a801b1f5c4f74003800229642b1800313a600b437d8cf7002a159c1d4801f01ad000e001800114b1000e01686fb123e000c512800d0c2a311c2b34003802a03cc01686fb140a296c2e086730a96000c48f80ef003a180c0098a5c803b020c00e80210dde09343ce400d99ee09b4005800c80271964025400d8a7e42a426780d8801700b400680da8003021c0068001072e004c00580bb0aa6) (ReplayFast.packedGroup 4 0x154028833b03860062008c0050282008c004800b086e00bc19086f3002230242f883dd002a000c1878a81154a2944496801f153e0854099807501e20112008c2fb002200140a080230012002c00786f308d2005c0158b57037e006606485310091005e1a8802f027a258c00e81bf01920122008c0050282008c00481930017204437981410d12220402e85f90fa240ec2e2800105f604f41ca846906a6009405b40098282001401186f300b61a24440805d0b6a11a4004800105f50026013813c800b05040748001000a00d411f82a100f600a417d803d008203342488cb908d21934325803b0012423c3cc8c7a80130bec005800907920084027400581d2000406f8141000a32e47a482fb002e00640088057006e0c9c091800908d203e421380690062330c02c802c803300147a48cb901d2000417d8009009a03dc0368f1308d2014c315818e802f03a400280471971001609180e901be00140a0864d0c9e1a4434480190066121400b8fe5072a01ec01b8f8f06420284001801a802f00e40a080df01d21a0c326812300a200fc00b804b080900ce01980390085006600082fb0016006202ec01709ce13bc2fd400f801e0504011405b800242b202cc0010ef50156000819280a7001c02f405180020c12005c00b001900fe0008456803b)) (q (ReplayFast.packedGroup 1 0x3d2c7a4803d028e193c00190a7001207e400680a1154e24b45b9801e80130f74072813c80030004002814100460024005800f005e004465c8faf0c9e) (ReplayFast.packedGroup 0 0x4c0038321000a1bcc0a080eb005e008c00090c7033a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24352 : (runProg 6 (evenMask 217) (s24352,get4 s24352 0) p24352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h74 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4238,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1179 u88 88),(R (R Z5588 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),Z6290,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7512 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,(R Z4650 u106 106),Z300,Z300⟩,⟨(R u90 Z1424 90),(R (R (R (R Z5754 u36 36) u100 100) u102 102) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2465 44),Z6510,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3292 127),Z7799,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z693 u10 10),(R Z5062 u78 78),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1657 u88 88),Z5855,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2672 u36 36),Z6692,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3585⟩,⟨⟨Z965,Z5247,Z965,Z965⟩,⟨Z2006,Z6080,Z2006,Z2006⟩,⟨Z2912,Z7018,Z2912,Z2912⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4454,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1208 u22 22),(R Z5636 u106 106),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2327,(R Z6356 u88 88),Z2327,Z2327⟩,⟨Z3200,(R Z7548 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z367,Z4771,Z367,Z367⟩,⟨Z1456,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z6554,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u79 Z747 79),(R (R Z5141 u78 78) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z5968,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u49 Z2718 49),Z6768,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3637⟩,⟨⟨Z982,(R (R (R Z5270 u36 36) u100 100) u106 106),Z982,Z982⟩,⟨Z2039,(R Z6182 u82 82),Z2039,Z2039⟩,⟨Z2977,(R Z7231 u82 82),Z2977,Z2977⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4522,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u74 Z1330 74) 90),(R Z5691 u106 106),(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨Z2353,(R Z6391 u88 88),Z2353,Z2353⟩,⟨(R u63 Z3235 63),Z7649,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4811,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5787 u36 36) u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2541,Z6599,Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5164 u78 78) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6866,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3684⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5308,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2080 u102 102),(R Z6206 u82 82),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z3025 63),(R Z7316 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4580 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5722 u102 102),Z1382,Z1382⟩,⟨Z2377,Z6458,Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z7709,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z4865 u36 36) u100 100),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6638,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3519⟩,⟨⟨Z917,(R (R Z5212 u36 36) u100 100),Z917,Z917⟩,⟨Z1926,Z6055,Z1926,Z1926⟩,⟨Z2855,Z6973,Z2855,Z2855⟩,Z3735⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2134 u73 73) u106 106),Z6248,(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R u44 Z3087 44),Z7430,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1188,(R Z5601 u106 106),Z1188,Z1188⟩,⟨Z2241,Z6302,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7518 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4678,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1431 90),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2501 u108 108),Z6534,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3296 127),Z7850,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z697 u10 10),(R Z5071 u78 78),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5860,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2682,Z6707,Z2682,Z2682⟩,Z3602⟩,⟨⟨Z970,Z5256,Z970,Z970⟩,⟨Z2016,Z6090,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7177 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1259 u26 26),(R Z5656 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2338,(R Z6364 u88 88),Z2338,Z2338⟩,⟨(R u118 Z3208 118),(R Z7565 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z375,(R Z4777 u106 106),Z375,Z375⟩,⟨Z1470,(R (R Z5774 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6559,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3378⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5148 u36 36) u78 78) u100 100) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5978,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6795 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3644⟩,⟨⟨Z986,(R (R Z5274 u36 36) u100 100),Z986,Z986⟩,⟨Z2046,(R Z6187 u82 82),Z2046,Z2046⟩,⟨(R Z2990 u26 26),(R Z7244 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4544,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1343,Z5706,Z1343,Z1343⟩,⟨Z2358,Z6410,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z7663,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4849 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u86 Z1528 86),(R (R Z5796 u102 102) u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2549 49),Z6604,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5176 u78 78) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,Z6027,Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z6907 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3697⟩,⟨⟨Z1023,Z5432,Z1023,Z1023⟩,⟨Z2084,(R Z6212 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3050 127),Z7336,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4588 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,(R Z5735 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6467,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3263 127),Z7727,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4878,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5824,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6644,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨Z940,Z5218,Z940,Z940⟩,⟨Z1933,Z6063,Z1933,Z1933⟩,⟨(R Z2880 u54 54),Z6979,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3749⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5468 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2139 44),Z6255,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3106,Z7443,Z3106,Z3106⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4354,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1192,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1192,Z1192⟩,⟨(R u44 Z2254 44),Z6312,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3163 127),(R Z7524 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4710,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1435 90),(R (R Z5762 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2505 u108 108),Z6539,(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5117 u36 36) u78 78) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5919,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6748 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3616⟩,⟨⟨Z974,(R Z5261 u106 106),Z974,Z974⟩,⟨Z2027,Z6099,Z2027,Z2027⟩,⟨(R u113 Z2952 113),(R Z7191 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4482,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1268 90),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,(R Z6372 u88 88),Z2344,Z2344⟩,⟨Z3215,Z7635,Z3215,Z3215⟩⟩,⟨⟨Z379,Z4800,Z379,Z379⟩,⟨Z1496,(R (R Z5779 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z5991,Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨Z990,(R Z5282 u102 102),Z990,Z990⟩,⟨(R Z2055 u36 36),(R Z6195 u82 82),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u90 Z2998 90),(R Z7265 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3885⟩⟩,⟨⟨⟨Z173,(R (R (R Z4556 u36 36) u100 100) u102 102),Z173,Z173⟩,⟨Z1355,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1355,Z1355⟩,⟨Z2362,Z6418,Z2362,Z2362⟩,⟨(R u127 Z3251 127),Z7674,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4856,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5801 u102 102) u106 106),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2569 113),Z6615,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5183 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z6038,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6947 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3704⟩,⟨⟨(R Z1048 u22 22),(R Z5447 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,(R Z6222 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3061 127),Z7345,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4602 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z5740,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6482,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z7742,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4891,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1628,Z5830,Z1628,Z1628⟩,⟨(R u113 Z2635 113),Z6662,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3547⟩,⟨⟨Z950,Z5235,Z950,Z950⟩,⟨Z1942,Z6068,Z1942,Z1942⟩,⟨(R u118 Z2886 118),Z6991,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3761⟩,⟨⟨Z1141,(R (R Z5472 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u44 Z2147 44),Z6264,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3115,(R Z7501 u88 88),Z3115,Z3115⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4430 u36 36) u100 100),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1202,(R (R Z5615 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨Z3175,(R Z7532 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z346 79),Z4726,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),(R (R Z5766 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2514 49),Z6544,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u79 Z743 79),(R Z5134 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u36 36),Z5955,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2698 u100 100),(R Z6757 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3620⟩,⟨⟨Z978,Z5266,Z978,Z978⟩,⟨Z2032,(R Z6174 u82 82),Z2032,Z2032⟩,⟨(R u113 Z2958 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4514 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1321 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2349,(R Z6379 u88 88),Z2349,Z2349⟩,⟨(R u118 Z3221 118),Z7644,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z392,(R Z4804 u102 102),Z392,Z392⟩,⟨Z1503,(R (R Z5783 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6588,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5158 u78 78) u102 102) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5998,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6828,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3670⟩,⟨⟨Z1006,(R Z5297 u106 106),Z1006,Z1006⟩,⟨Z2076,(R Z6200 u82 82),Z2076,Z2076⟩,⟨(R u90 Z3009 90),(R Z7308 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3982⟩⟩,⟨⟨⟨Z194,(R (R Z4572 u36 36) u100 100),Z194,Z194⟩,⟨Z1364,(R (R Z5714 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2366,Z6450,Z2366,Z2366⟩,⟨(R u127 Z3255 127),Z7693,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5805 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6620,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3505⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5192 u78 78),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1920 u102 102),Z6043,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6955 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3729⟩,⟨⟨(R u86 Z1057 86),Z5458,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2121,Z6234,Z2121,Z2121⟩,⟨Z3073,Z7380,Z3073,Z3073⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4630,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5750,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6495,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7758,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4898,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z5843 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2665,Z6671,Z2665,Z2665⟩,Z3559⟩,⟨⟨Z961,(R Z5240 u106 106),Z961,Z961⟩,⟨Z1978,Z6074,Z1978,Z1978⟩,⟨(R u118 Z2897 118),Z6997,(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3765⟩,⟨⟨Z1167,Z5499,Z1167,Z1167⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R Z3121 u108 108),(R Z7505 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4216 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4242,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1180 u88 88),(R Z5591 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),Z6291,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7513 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4658 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1428 76),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2478,Z6519,Z2478,Z2478⟩,⟨(R u127 Z3293 127),Z7807,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5063 u36 36) u78 78) u100 100),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5857,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),Z6699,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3589⟩,⟨⟨Z966,(R (R Z5248 u36 36) u100 100),Z966,Z966⟩,⟨Z2007,Z6086,Z2007,Z2007⟩,⟨(R u49 Z2920 49),Z7026,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z5639,Z1235,Z1235⟩,⟨Z2328,(R Z6358 u88 88),Z2328,Z2328⟩,⟨(R Z3201 u54 54),(R Z7549 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z369,Z4773,Z369,Z369⟩,⟨Z1464,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6555,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3357⟩,⟨⟨(R u79 Z748 79),(R Z5144 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5970,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6772,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨Z983,(R (R Z5271 u36 36) u100 100),Z983,Z983⟩,⟨Z2040,(R Z6183 u82 82),Z2040,Z2040⟩,⟨(R Z2987 u26 26),(R Z7234 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4534,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 (R u74 Z1333 74) 90),(R Z5692 u106 106),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨Z2355,(R Z6398 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7651,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4828 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5788 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6600,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3464⟩,⟨⟨(R u79 Z792 79),(R Z5166 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,Z6016,Z1873,Z1873⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6901 u82 82),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3688⟩,⟨⟨(R Z1020 u82 82),Z5309,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2081 u100 100),(R Z6207 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3037 63),(R Z7317 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4582 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1388,(R Z5723 u102 102),Z1388,Z1388⟩,⟨(R (R Z2395 u102 102) u106 106),Z6460,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),Z7711,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4866 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5818 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6639,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3521⟩,⟨⟨Z922,(R Z5213 u102 102),Z922,Z922⟩,⟨Z1928,Z6056,Z1928,Z1928⟩,⟨Z2859,Z6974,Z2859,Z2859⟩,Z3738⟩,⟨⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5465 u36 36) u100 100),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z2135 u73 73),Z6250,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u44 Z3091 44),Z7434,(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1189,Z5605,Z1189,Z1189⟩,⟨(R u44 Z2243 44),Z6307,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3153 127),(R Z7519 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4694,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2502 u108 108),Z6535,(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z726 15),(R Z5072 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5861,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z6708,Z2684,Z2684⟩,Z3613⟩,⟨⟨Z971,Z5257,Z971,Z971⟩,⟨Z2022,Z6091,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z7181 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4474 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1260 u26 26),Z5659,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2339,(R Z6367 u88 88),Z2339,Z2339⟩,⟨(R u118 Z3211 118),Z7581,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z376,Z4780,Z376,Z376⟩,⟨Z1471,(R (R Z5775 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z5979,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6799 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3645⟩,⟨⟨Z987,(R (R Z5275 u36 36) u100 100),Z987,Z987⟩,⟨Z2050,(R Z6190 u82 82),Z2050,Z2050⟩,⟨(R Z2991 u26 26),(R Z7245 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4546,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1344,Z5707,Z1344,Z1344⟩,⟨Z2359,Z6411,Z2359,Z2359⟩,⟨(R u127 Z3248 127),Z7669,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4850 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5797 u102 102) u106 106),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2550 49),Z6607,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5177 u78 78) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R Z6034 u82 82),Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6909 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3699⟩,⟨⟨Z1037,(R (R Z5433 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2095,(R Z6218 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z7339,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4590 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R Z5736 u106 106),Z1393,Z1393⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6470,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z7729,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4883 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1606,Z5825,Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6651,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨Z941,Z5219,Z941,Z941⟩,⟨Z1935,Z6064,Z1935,Z1935⟩,⟨(R Z2881 u54 54),Z6981,(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3756⟩,⟨⟨Z1129,(R (R Z5469 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2141,Z6256,Z2141,Z2141⟩,⟨Z3108,(R Z7489 u88 88),Z3108,Z3108⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4360,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1199,(R (R Z5611 u36 36) u100 100),Z1199,Z1199⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6314,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R Z7527 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4714,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5763 u36 36) u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R u15 Z734 15),(R (R Z5120 u78 78) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1712,Z5939,Z1712,Z1712⟩,⟨Z2695,(R (R Z6750 u82 82) u88 88),Z2695,Z2695⟩,Z3617⟩,⟨⟨Z975,Z5263,Z975,Z975⟩,⟨Z2028,Z6100,Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1287 u73 73),(R (R Z5664 u36 36) u100 100),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨Z2345,(R Z6374 u88 88),Z2345,Z2345⟩,⟨(R u118 Z3217 118),Z7636,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z380,Z4801,Z380,Z380⟩,⟨Z1497,(R (R Z5780 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6576,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5992,Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6822,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨Z995,(R Z5283 u102 102),Z995,Z995⟩,⟨Z2064,(R Z6196 u82 82),Z2064,Z2064⟩,⟨Z3002,(R Z7275 u82 82),Z3002,Z3002⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4560 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1356,(R (R Z5711 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2363,Z6422,Z2363,Z2363⟩,⟨(R u127 Z3252 127),Z7677,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4857,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1539 90),(R Z5802 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2570 113),Z6616,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z6039,Z1913,Z1913⟩,⟨(R u127 Z2840 127),(R Z6949 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩,⟨⟨(R u86 Z1051 86),(R (R Z5454 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2107,(R Z6223 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3062 127),Z7346,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z4606 u102 102),Z247,Z247⟩,⟨Z1403,Z5743,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6483,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4892,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z5831,Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨Z951,Z5236,Z951,Z951⟩,⟨(R Z1945 u54 54),Z6070,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2888 118),Z6993,(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3762⟩,⟨⟨Z1142,(R Z5478 u102 102),Z1142,Z1142⟩,⟨(R u44 Z2148 44),Z6266,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3118 u108 108),(R Z7502 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4434 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1203 u22 22),(R (R Z5616 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2300,Z6346,Z2300,Z2300⟩,⟨Z3177,(R Z7539 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z353,Z4730,Z353,Z353⟩,⟨(R u76 Z1440 76),(R (R Z5767 u36 36) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2515 49),Z6546,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u79 Z744 79),(R Z5135 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u36 36),(R Z5962 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2699 u100 100),(R Z6761 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3632⟩,⟨⟨Z979,Z5267,Z979,Z979⟩,⟨Z2033,(R Z6175 u82 82),Z2033,Z2033⟩,⟨Z2961,(R (R Z7208 u82 82) u88 88),Z2961,Z2961⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4516 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R (R Z5671 u36 36) u100 100),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨Z2350,(R Z6386 u88 88),Z2350,Z2350⟩,⟨(R u118 Z3223 118),Z7645,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z394,Z4807,Z394,Z394⟩,⟨Z1504,(R (R Z5784 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6590,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3455⟩,⟨⟨(R u15 Z768 15),(R (R Z5159 u78 78) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z6000,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6835,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3675⟩,⟨⟨Z1016,Z5299,Z1016,Z1016⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6202 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z3012 u106 106),(R Z7309 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4574 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,(R (R Z5715 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2367,Z6454,Z2367,Z2367⟩,⟨(R u127 Z3256 127),Z7694,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4862 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6627,Z2594,Z2594⟩,Z3506⟩,⟨⟨(R Z887 u22 22),Z5209,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1922 u102 102),(R Z6048 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6956 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3730⟩,⟨⟨(R u86 Z1058 86),Z5460,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2130 u106 106),(R Z6238 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3082,(R Z7400 u88 88),Z3082,Z3082⟩,(R (R (R Z4150 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4634,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5751,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6498,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z7763,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4901,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R Z1654 u88 88),(R Z5845 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2669,Z6672,Z2669,Z2669⟩,Z3560⟩,⟨⟨Z962,Z5243,Z962,Z962⟩,⟨Z2001,Z6075,Z2001,Z2001⟩,⟨(R u118 Z2899 118),Z7000,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z3793⟩,⟨⟨Z1168,Z5503,Z1168,Z1168⟩,⟨(R u44 Z2191 44),Z6278,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3122 u108 108),(R Z7508 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4218 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4244,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1181,(R (R Z5598 u36 36) u100 100),Z1181,Z1181⟩,⟨(R Z2238 u108 108),Z6292,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7514 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4662 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1429,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1429,Z1429⟩,⟨Z2494,Z6522,Z2494,Z2494⟩,⟨(R u127 Z3294 127),Z7831,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,(R (R Z5066 u78 78) u106 106),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5858,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6700,Z2678,Z2678⟩,Z3591⟩,⟨⟨Z967,(R Z5251 u106 106),Z967,Z967⟩,⟨Z2009,Z6087,Z2009,Z2009⟩,⟨(R u49 Z2921 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4466,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1247,(R (R Z5653 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2329,(R Z6362 u88 88),Z2329,Z2329⟩,⟨(R Z3202 u54 54),(R Z7551 u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z372,(R (R Z4774 u36 36) u100 100),Z372,Z372⟩,⟨Z1465,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6556,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3359⟩,⟨⟨(R u79 Z749 79),(R Z5145 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z5974 u88 88),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6776,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3641⟩,⟨⟨Z984,(R (R Z5272 u36 36) u100 100),Z984,Z984⟩,⟨Z2044,(R Z6184 u82 82),Z2044,Z2044⟩,⟨(R Z2988 u26 26),(R Z7235 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3877⟩⟩,⟨⟨⟨Z139,Z4538,Z139,Z139⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5694,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2356,(R Z6399 u88 88),Z2356,Z2356⟩,⟨(R u63 Z3238 63),Z7656,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4836,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5789 u102 102) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6602,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u79 Z793 79),(R Z5167 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z6018,Z1885,Z1885⟩,⟨Z2806,(R (R Z6903 u82 82) u88 88),Z2806,Z2806⟩,Z3690⟩,⟨⟨(R Z1021 u88 88),Z5312,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6210 u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3045 127),(R Z7319 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4584 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1389,(R Z5724 u102 102),Z1389,Z1389⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6462,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3261 127),Z7714,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z4867 u36 36) u100 100),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6640,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3522⟩,⟨⟨Z938,Z5214,Z938,Z938⟩,⟨Z1929,Z6058,Z1929,Z1929⟩,⟨Z2865,Z6975,Z2865,Z2865⟩,Z3739⟩,⟨⟨(R u118 (R u86 Z1112 86) 118),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u44 Z2137 44),Z6252,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3099,Z7437,Z3099,Z3099⟩,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1190,Z5607,Z1190,Z1190⟩,⟨(R u44 Z2245 44),Z6310,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3154 127),(R Z7521 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4698,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1433 90),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2503 u108 108),Z6536,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5887 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,Z6719,Z2688,Z2688⟩,Z3614⟩,⟨⟨Z972,(R (R Z5258 u36 36) u100 100),Z972,Z972⟩,⟨Z2024,Z6092,Z2024,Z2024⟩,⟨(R u113 Z2946 113),(R Z7185 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4476 u36 36) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1262 90),Z5660,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2342,(R Z6368 u88 88),Z2342,Z2342⟩,⟨(R u118 Z3212 118),Z7633,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z377,Z4781,Z377,Z377⟩,⟨Z1494,(R (R Z5776 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6567,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z5982,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6802 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨Z988,(R (R Z5276 u36 36) u100 100),Z988,Z988⟩,⟨(R Z2051 u36 36),(R Z6191 u82 82),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2992,(R Z7249 u82 82),Z2992,Z2992⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4550,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1349,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1349,Z1349⟩,⟨Z2360,Z6412,Z2360,Z2360⟩,⟨(R u127 Z3249 127),Z7670,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4853,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1533 90),(R (R Z5798 u102 102) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5178 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z6035 u82 82),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6910 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨(R Z1044 u22 22),Z5443,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2096,(R Z6219 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7340,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4593 u102 102) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,(R Z5737 u106 106),Z1394,Z1394⟩,⟨Z2401,Z6471,Z2401,Z2401⟩,⟨(R u63 Z3266 63),Z7733,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4889,Z618,Z618⟩,⟨Z1617,Z5826,Z1617,Z1617⟩,⟨(R u113 Z2633 113),Z6659,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3540⟩,⟨⟨Z948,Z5220,Z948,Z948⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R Z2883 u54 54),Z6988,(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3758⟩,⟨⟨Z1130,(R (R Z5470 u36 36) u100 100),Z1130,Z1130⟩,⟨Z2142,Z6258,Z2142,Z2142⟩,⟨Z3110,(R Z7490 u88 88),Z3110,Z3110⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,(R (R Z5613 u36 36) u100 100),Z1200,Z1200⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6323,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3165 127),(R Z7528 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4718,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1437 76),(R (R Z5764 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2510 49),Z6542,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5128 u36 36) u78 78) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1729,Z5951,Z1729,Z1729⟩,⟨(R Z2696 u100 100),(R Z6752 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3618⟩,⟨⟨Z976,Z5264,Z976,Z976⟩,⟨Z2029,(R Z6170 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4502,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2347,(R Z6375 u88 88),Z2347,Z2347⟩,⟨(R u118 Z3218 118),Z7639,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z383,Z4802,Z383,Z383⟩,⟨Z1499,(R (R Z5781 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6580,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3399⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5994,Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z6825,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩,⟨⟨Z1004,(R Z5295 u106 106),Z1004,Z1004⟩,⟨Z2065,(R Z6198 u82 82),Z2065,Z2065⟩,⟨(R u90 Z3004 90),(R Z7293 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z3939 u102 102)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1361,(R (R Z5712 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2364,Z6423,Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z7682,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1541 86),(R Z5803 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6618,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5189 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z6040,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6951 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3725⟩,⟨⟨(R u86 Z1052 86),(R Z5455 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2108,(R Z6230 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z7349,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z262,(R Z4610 u102 102),Z262,Z262⟩,⟨Z1412,Z5747,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6490,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7750,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4893,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1630,(R Z5839 u106 106),Z1630,Z1630⟩,⟨Z2645,Z6664,Z2645,Z2645⟩,Z3555⟩,⟨⟨Z952,(R (R Z5237 u36 36) u100 100),Z952,Z952⟩,⟨(R Z1950 u54 54),Z6071,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2891,Z6994,Z2891,Z2891⟩,Z3763⟩,⟨⟨Z1153,(R Z5491 u106 106),Z1153,Z1153⟩,⟨(R u44 Z2150 44),Z6270,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3119,(R Z7503 u88 88),Z3119,Z3119⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4438,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1204 u22 22),(R Z5623 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2319,Z6347,Z2319,Z2319⟩,⟨Z3196,(R Z7543 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z365,(R (R (R Z4758 u36 36) u78 78) u100 100),Z365,Z365⟩,⟨Z1447,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6547,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u79 Z745 79),(R Z5136 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),(R Z5963 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R Z6765 u88 88),Z2700,Z2700⟩,Z3633⟩,⟨⟨Z980,(R (R (R Z5268 u36 36) u100 100) u102 102),Z980,Z980⟩,⟨Z2034,(R (R Z6178 u82 82) u88 88),Z2034,Z2034⟩,⟨Z2965,(R (R Z7212 u82 82) u88 88),Z2965,Z2965⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4518 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 (R u74 Z1326 74) 90),(R Z5674 u102 102),(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨Z2351,(R Z6388 u88 88),Z2351,Z2351⟩,⟨Z3226,Z7646,Z3226,Z3226⟩⟩,⟨⟨(R Z400 u88 88),Z4809,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1510,(R (R Z5785 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2539 113),Z6592,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5160 u78 78) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),Z6003,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6836,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3680⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5303,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6203 u82 82),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3018,(R Z7312 u88 88),Z3018,Z3018⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4576 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,(R (R Z5716 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2368,Z6455,Z2368,Z2368⟩,⟨(R u127 Z3257 127),Z7696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4863 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6628,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3510⟩,⟨⟨(R Z888 u26 26),Z5210,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6971,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3732⟩,⟨⟨Z1063,Z5461,Z1063,Z1063⟩,⟨(R (R Z2131 u73 73) u106 106),Z6242,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u44 Z3085 44),(R Z7404 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4638,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1422 90),Z5752,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6503,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7765,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z691,(R Z5060 u78 78),Z691,Z691⟩,⟨Z1655,(R Z5849 u106 106),Z1655,Z1655⟩,⟨(R Z2670 u36 36),Z6690,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3575⟩,⟨⟨Z963,Z5245,Z963,Z963⟩,⟨Z2002,Z6078,Z2002,Z2002⟩,⟨Z2902,Z7009,Z2902,Z2902⟩,Z3794⟩,⟨⟨(R Z1176 u88 88),Z5506,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨(R Z3123 u108 108),(R Z7509 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4226 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1187,(R Z5599 u102 102),Z1187,Z1187⟩,⟨(R Z2240 u108 108),(R Z6295 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7515 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4666 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1430 76),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2495,Z6530,Z2495,Z2495⟩,⟨(R u127 Z3295 127),Z7839,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z696 u10 10),(R Z5069 u78 78),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5859,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z6706,Z2680,Z2680⟩,Z3595⟩,⟨⟨Z969,Z5254,Z969,Z969⟩,⟨Z2015,Z6088,Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R Z7176 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R Z1257 u26 26),(R Z5654 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2330,(R Z6363 u88 88),Z2330,Z2330⟩,⟨(R Z3203 u54 54),(R Z7563 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z374,(R Z4775 u102 102),Z374,Z374⟩,⟨Z1468,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1468,Z1468⟩,⟨(R u113 Z2528 113),Z6558,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3375⟩,⟨⟨(R u79 Z751 79),(R Z5146 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R Z5975 u88 88),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6794 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3642⟩,⟨⟨Z985,(R (R Z5273 u36 36) u100 100),Z985,Z985⟩,⟨Z2045,(R Z6186 u82 82),Z2045,Z2045⟩,⟨(R Z2989 u26 26),(R Z7237 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4542,Z141,Z141⟩,⟨Z1341,Z5704,Z1341,Z1341⟩,⟨Z2357,Z6402,Z2357,Z2357⟩,⟨(R u63 Z3239 63),Z7660,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4839 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5791 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z6603,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R u79 Z794 79),(R (R Z5174 u78 78) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1893,Z6026,Z1893,Z1893⟩,⟨(R u63 Z2808 63),(R Z6905 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3691⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z5431,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2083,(R Z6211 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z7321,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4586 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,Z5726,Z1390,Z1390⟩,⟨(R (R Z2398 u78 78) u102 102),Z6466,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3262 127),Z7722,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4873 u102 102),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5823,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6643,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨Z939,(R Z5215 u106 106),Z939,Z939⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨Z2878,Z6978,Z2878,Z2878⟩,Z3741⟩,⟨⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5467 u36 36) u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u44 Z2138 44),Z6254,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3101,Z7440,Z3101,Z3101⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4330 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1191,Z1191⟩,⟨(R u44 Z2248 44),Z6311,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3162 127),(R Z7523 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4706,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2504,Z6538,Z2504,Z2504⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5095 u78 78) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5915,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z6727,Z2691,Z2691⟩,Z3615⟩,⟨⟨Z973,(R Z5259 u102 102),Z973,Z973⟩,⟨Z2025,Z6098,Z2025,Z2025⟩,⟨(R u113 Z2947 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4478 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1265 90),Z5661,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2343,(R Z6371 u88 88),Z2343,Z2343⟩,⟨(R u118 Z3214 118),Z7634,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z378,Z4782,Z378,Z378⟩,⟨Z1495,(R (R Z5777 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6570,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3393⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5152 u36 36) u78 78) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z5990,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6803 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨Z989,(R Z5281 u102 102),Z989,Z989⟩,⟨(R Z2052 u36 36),(R Z6194 u82 82),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u90 Z2995 90),(R Z7250 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1350,(R (R Z5709 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2361,Z6414,Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z7672,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨(R u86 Z1535 86),(R (R Z5800 u102 102) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6614,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5179 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z6036 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6918 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩,⟨⟨(R Z1046 u22 22),(R (R Z5444 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,(R Z6220 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z7344,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4598 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1399,Z5739,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6478,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z7741,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4890,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1624,Z5827,Z1624,Z1624⟩,⟨(R u113 Z2634 113),Z6660,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩,⟨⟨Z949,Z5221,Z949,Z949⟩,⟨Z1939,Z6067,Z1939,Z1939⟩,⟨Z2884,Z6989,Z2884,Z2884⟩,Z3759⟩,⟨⟨Z1133,(R (R Z5471 u36 36) u100 100),Z1133,Z1133⟩,⟨Z2144,Z6262,Z2144,Z2144⟩,⟨Z3112,(R Z7494 u88 88),Z3112,Z3112⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4426,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1201,(R (R Z5614 u36 36) u100 100),Z1201,Z1201⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6327,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨(R u127 Z3166 127),(R Z7530 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4722,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1438,(R (R Z5765 u36 36) u100 100),Z1438,Z1438⟩,⟨(R u49 Z2511 49),Z6543,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u79 Z742 79),(R (R Z5131 u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u36 36),Z5954,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2697 u100 100),(R Z6753 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3619⟩,⟨⟨Z977,Z5265,Z977,Z977⟩,⟨Z2030,(R Z6172 u82 82),Z2030,Z2030⟩,⟨(R u113 Z2956 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4510,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R (R Z5669 u36 36) u100 100),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨Z2348,(R Z6378 u88 88),Z2348,Z2348⟩,⟨(R u118 Z3220 118),Z7643,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z386,(R (R Z4803 u36 36) u100 100),Z386,Z386⟩,⟨Z1500,(R (R Z5782 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6586,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3451⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5156 u36 36) u78 78) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z5996,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 Z2781 118),Z6826,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3668⟩,⟨⟨Z1005,(R Z5296 u106 106),Z1005,Z1005⟩,⟨Z2066,(R Z6199 u82 82),Z2066,Z2066⟩,⟨(R u90 Z3006 90),(R Z7307 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4568 u36 36) u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1363,(R (R Z5713 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2365,Z6438,Z2365,Z2365⟩,⟨(R u127 Z3254 127),Z7691,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4860 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5804 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6619,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3500⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5191 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1919 u102 102),Z6042,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6952 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3726⟩,⟨⟨(R u86 Z1053 86),(R Z5457 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2109,(R Z6231 u82 82),Z2109,Z2109⟩,⟨Z3071,Z7373,Z3071,Z3071⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4618 u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1416 u26 26),Z5749,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6494,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z7755,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4894,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1631,(R Z5840 u106 106),Z1631,Z1631⟩,⟨Z2647,Z6670,Z2647,Z2647⟩,Z3557⟩,⟨⟨Z960,(R Z5238 u102 102),Z960,Z960⟩,⟨Z1977,Z6072,Z1977,Z1977⟩,⟨(R u118 Z2896 118),Z6995,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3764⟩,⟨⟨Z1154,Z5496,Z1154,Z1154⟩,⟨Z2153,Z6271,Z2153,Z2153⟩,⟨(R Z3120 u108 108),(R Z7504 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4214 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4450,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1205 u22 22),Z5626,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2326,(R Z6354 u88 88),Z2326,Z2326⟩,⟨(R Z3198 u54 54),(R Z7546 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z366,Z4769,Z366,Z366⟩,⟨Z1452,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5138 u36 36) u78 78) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1737,Z5966,Z1737,Z1737⟩,⟨(R u49 Z2713 49),Z6767,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3635⟩,⟨⟨Z981,(R (R Z5269 u36 36) u100 100),Z981,Z981⟩,⟨Z2038,(R (R Z6179 u82 82) u88 88),Z2038,Z2038⟩,⟨Z2968,(R Z7228 u82 82),Z2968,Z2968⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4520 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1327 90),Z5681,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2352,(R Z6390 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3232 63),Z7648,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z401,Z4810,Z401,Z401⟩,⟨Z1516,(R (R Z5786 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6598,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5161 u78 78) u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,Z6007,Z1817,Z1817⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6865,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3682⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z5307,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6204 u82 82),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3024 63),(R Z7313 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4578 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1376,(R Z5720 u102 102),Z1376,Z1376⟩,⟨Z2371,Z6456,Z2371,Z2371⟩,⟨(R u127 Z3258 127),Z7705,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4864 u36 36) u100 100),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6631,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5211,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1925,Z6054,Z1925,Z1925⟩,⟨(R u127 Z2852 127),Z6972,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩,⟨⟨Z1075,Z5462,Z1075,Z1075⟩,⟨(R (R Z2133 u73 73) u106 106),Z6246,(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z3086,Z7412,Z3086,Z3086⟩,(R (R Z4154 u78 78) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z4646,(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2454,Z6507,Z2454,Z2454⟩,⟨(R u127 Z3291 127),Z7767,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z5061 u78 78),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1656 u88 88),Z5853,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2671 u36 36),Z6691,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3579⟩,⟨⟨Z964,Z5246,Z964,Z964⟩,⟨Z2004,Z6079,Z2004,Z2004⟩,⟨(R Z2910 u88 88),Z7012,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3799⟩,⟨⟨(R Z1177 u88 88),Z5587,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2230,Z6282,Z2230,Z2230⟩,⟨Z3124,(R Z7511 u88 88),Z3124,Z3124⟩,Z4234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24352 ok24352)
