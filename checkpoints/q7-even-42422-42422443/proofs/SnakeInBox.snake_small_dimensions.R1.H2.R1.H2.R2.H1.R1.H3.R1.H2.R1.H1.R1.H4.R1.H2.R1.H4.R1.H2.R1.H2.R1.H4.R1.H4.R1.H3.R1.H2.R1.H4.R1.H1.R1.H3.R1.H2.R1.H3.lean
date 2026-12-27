import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 1062970465587101788) (lf 57349)) (node (lf 2214830105) (lf 131951059927056) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285601103884) (lf 8265123239698251857992) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211023) (lf 7231925394598193938444) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3309933) (lf 5033517067) (lf 5033517067)) (node (lf 131954281660560) (lf 9150566928849641881624) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 1004423672578670604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 891794097059708948) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 82814444134824463330082835) (lf 1135014318682636312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138001260109995) (lf 138550143057966) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304989) (lf 1004423676336767044) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606910172) (lf 107758045659174) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1946378259) (lf 1116999922454822970) (lf 1946378259) (lf 1946378259)) (node (lf 127007083520135) (lf 138554572243056) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 5905874952) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 8707773037675025088580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 15100813465) (lf 8264843990133075312664) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 9150666036628746534988) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 7748542315054057996300) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852171315) (lf 7084333436405832597532) (lf 7852171315) (lf 7852171315)) (node (lf 66526426882073) (lf 14965588004) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 1062930883168501780) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 12080930868) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389042205) (lf 123157516910646) (lf 8389042205) (lf 8389042205)) (node (lf 1827031) (lf 1564760) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 97867943788586) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 1117002671837872200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 990899676335603720) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424537) (lf 1062957271447568452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 138548666662936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026183699) (lf 9298167939321234718810) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 1062926485121859596) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379332) (lf 878285499884830736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11437512784544503578646) (lf 8043645193033766928412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003407790235) (lf 122608700391462) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 107759119400996) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147925125) (lf 16107044899) (lf 12147925125) (lf 12147925125)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1062972121699680338) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 107764085456946) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 9298140896832749518900) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 1062964968028782600) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 120959835799626) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 9298023787849274884120) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443400341) (lf 1826824) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681396) (lf 81369766346772) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892968591) (lf 878300893584719896) (lf 13892968591) (lf 13892968591)) (node (lf 1482905) (lf 8043744272225569259548) (lf 1482905) (lf 1482905)) (node (lf 68725718491165) (lf 1004413779524010034) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615725) (lf 16375513124) (lf 8389615725) (lf 8389615725))) (node (node (lf 14429642887) (lf 927848737702264884) (lf 14429642887) (lf 14429642887)) (node (lf 15369576645) (lf 136353133035596) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 1062926485121237000) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 990889780731117618) (lf 3187075) (lf 3187075))) (node (node (lf 778255) (lf 8264825971336519286800) (lf 778255) (lf 778255)) (node (lf 8634058123378647646346) (lf 9150485886046581620800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091627) (lf 7748299120674179547148) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 852056) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 8265006115321614434320) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 9298167929425630068808) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 7453367388276404027404) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 100066027552796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 122605478903828) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 115458653700116) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 109963242962996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353229) (lf 14966898758) (lf 16980353229) (lf 16980353229)) (node (lf 1056887) (lf 13556596774) (lf 1056887) (lf 1056887))) (node (node (lf 3959644179) (lf 981890282822516800) (lf 3959644179) (lf 3959644179)) (node (lf 127008023044231) (lf 8264952088618760306734) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 311304) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 120959433146436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 12322848423038629232654) (lf 9150548944137946316878) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 9002920912068589207564) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797112474236461060) (lf 3539321) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3557072917) (lf 7527082315773431414812) (lf 3557072917) (lf 3557072917)) (node (lf 66526426767385) (lf 122609103093796) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926621122649) (lf 891810587452260388) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10182836931263069331460) (lf 12885426211) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 532543) (lf 109963645616186) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 14967079004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 909820590197129258) (lf 2023663) (lf 2023663))) (node (node (lf 1946378253) (lf 981896882039767116) (lf 1946378253) (lf 1946378253)) (node (lf 57730333745161) (lf 8265006135112823734324) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860044872) (lf 108857557303304) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244315) (lf 9002920943954426413126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 7379508360984463310872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 9298276037806919712880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 1062926485121990668) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 900827137522073616) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161174) (lf 7527172387765978988572) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029609626) (lf 1826854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 13288128548) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910023) (lf 16644595832) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 112163608428616) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 129757338239064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 9002902918560800620594) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117288054694580748428) (lf 1008926176385433690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 7379562422871689527354) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 129749620555784) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 8707809069770579001418) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3260771) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452239) (lf 8265042148516679974936) (lf 16040452239) (lf 16040452239)) (node (lf 16443285653) (lf 134155384815624) (lf 16443285653) (lf 16443285653)) (node (lf 139104933028083) (lf 7231925398996240449556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971768328) (lf 900827138058944536) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2040001) (lf 9298140883638609985564) (lf 2040001) (lf 2040001)) (node (lf 12839492374438441746460) (lf 122607492595762) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8389501021) (lf 129749620555812) (lf 8389501021) (lf 8389501021))) (node (node (lf 48929945346069) (lf 1008905283517022260) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412634141899923931268) (lf 138552290541646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 882786895388639240) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 9003001997752602951730) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 8264843985735028801552) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 9150512907644345892928) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 882782497342259212) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 129757136912476) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 6509830161) (lf 8043708236831480463376) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 9298122895628379537484) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 8117450174931155845132) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3539313) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 112160655638556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951382) (lf 1004413777510744084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113038991888536552793096246) (lf 129752305074196) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161240211) (lf 900827138327379996) (lf 14161240211) (lf 14161240211)) (node (lf 4362559517) (lf 119858847760436) (lf 4362559517) (lf 4362559517)) (node (lf 9298167940976811278492) (lf 14966931530) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974959) (lf 14764703782) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 963880284506996808) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 909824986230177800) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 8707809066472044118084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 8855446074954330406990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 9396092940) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148170901) (lf 8855256896282189807644) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278219) (lf 1826852) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515480) (lf 97862440861732) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12147925139) (lf 13423370312) (lf 12147925139) (lf 12147925139)) (node (lf 1581247) (lf 131953878499386) (lf 1581247) (lf 1581247)) (node (lf 123709958095008) (lf 1826920) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958079) (lf 11409358890) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 1135019269370642508) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490503876) (lf 8265042163909842763828) (lf 13490503876) (lf 13490503876)) (node (lf 8255283307) (lf 1062960569982205960) (lf 8255283307) (lf 8255283307)) (node (lf 3440927) (lf 134153707094086) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 7084387477402337886232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309248211) (lf 122605478772744) (lf 16309248211) (lf 16309248211)) (node (lf 16309182643) (lf 9932406804) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1116999919636250640) (lf 5301985295) (lf 5301985295)) (node (lf 12953510041) (lf 9150485866255372320796) (lf 12953510041) (lf 12953510041)) (node (lf 68725987057755) (lf 134155384815654) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 13556596772) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 900827139535339566) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1099008066416705644) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 115460666966066) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489035404) (lf 1117015860944044099) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410416455883) (lf 9298059835337991585850) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792478797) (lf 1098999263142838280) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195179) (lf 1098989367538155594) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143287027277830) (lf 3211625) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433745) (lf 8265060162915189489688) (lf 1433745) (lf 1433745)) (node (lf 134154513055892) (lf 1004400582834143244) (lf 134154513055892) (lf 134154513055892)) (node (lf 139104933028069) (lf 801722103438393364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 963859940656201752) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1099000916571226162) (lf 14832853197) (lf 14832853197)) (node (lf 139105067180253) (lf 134148204068900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330573015638421454868) (lf 963877534855512118) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 47834057990151) (lf 138552827412566) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 945837291111350280) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7748524331441874059332) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 100065222246416) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 9298167925027583557696) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 945832893064970252) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277117) (lf 134156257230956) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 9298167898639304491024) (lf 12953329821) (lf 12953329821)) (node (lf 1062962225558880396) (lf 9298140910026889052236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 7453376395475658784780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143932939) (lf 3309941) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929061901273685835922) (lf 123155772080156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 1004418175557320724) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 1062930883168370708) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389091357) (lf 138550545711156) (lf 8389091357) (lf 8389091357)) (node (lf 778327) (lf 1099000918181838922) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 1062970465587003430) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 1008916274136809539) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 7379535397975390371892) (lf 57729259987013) (lf 57729259987013)) (node (lf 135255904018630) (lf 1062947375842476040) (lf 135255904018630) (lf 135255904018630)) (node (lf 3195157) (lf 1062957271447437380) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 119856968712216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 9298140915524447191126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 8707809035685718540300) (lf 7986896947) (lf 7986896947))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 9150422815860589019164) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357895706) (lf 129757338239012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130805) (lf 909834881834975268) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147957909) (lf 14362894422) (lf 12147957909) (lf 12147957909)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 16375513183) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1062942977796276266) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 1117005970372755534) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081294923) (lf 8265060178308352278580) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 14764703752) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 1098987168514900038) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8043645190834743672856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482323) (lf 122608700391432) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867109) (lf 1062930883167944724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 10939990040) (lf 11745222795) (lf 11745222795)) (node (lf 16711606425) (lf 8265060165114212745244) (lf 16711606425) (lf 16711606425)) (node (lf 68725718605853) (lf 1099000916034355242) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 720932) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 1116999921649516590) (lf 14429659287) (lf 14429659287)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 882782497342062600) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 129754318340146) (lf 17248952545) (lf 17248952545))) (node (node (lf 221207) (lf 1135043458626453624) (lf 221207) (lf 221207)) (node (lf 129207314768011) (lf 7527172407557188288576) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429734148749317144652) (lf 666609713215078412) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326251) (lf 14093582418) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885787659) (lf 3342697) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 8265069170114444247064) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587207) (lf 9396019212) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 7748515297854340235284) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 1008913529116033048) (lf 5570207763) (lf 5570207763)) (node (lf 3959775259) (lf 105564793733166) (lf 3959775259) (lf 3959775259)) (node (lf 121510733389981) (lf 14966882372) (lf 121510733389981) (lf 121510733389981)) (node (lf 139104664527069) (lf 882803388063301670) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893333) (lf 1135014320695902262) (lf 10268893333) (lf 10268893333)) (node (lf 127007486189767) (lf 131956428636256) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564517) (lf 1062930883167813640) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 111063828348996) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 112159850332176) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 9150503904843137646664) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399366860) (lf 1098955282677268492) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3473729) (lf 1098999263142838360) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1098999263142936668) (lf 90117)) (node (lf 2214830097) (lf 136349106503696) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871749) (lf 9150566955237920948296) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 801717706465624076) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9150593950447406153752) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 122604942589964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 111060607123476) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 10469269532) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 100067638165556) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218701) (lf 1062972120760156228) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703836) (lf 1062957271447273510) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946378251) (lf 900827140743299136) (lf 1946378251) (lf 1946378251)) (node (lf 127008023109831) (lf 138555109113976) (lf 127008023109831) (lf 127008023109831)) (node (lf 134156258156740) (lf 6979616776) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195149) (lf 9002920942854914785348) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3408207) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 8855139800492854706200) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 9298239989218691383372) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171752) (lf 909804096448970764) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 7600842270470639566876) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 122606955348004) (lf 66526963769417) (lf 66526963769417)) (node (lf 9150697582724241866934) (lf 311332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931263069331474) (lf 12080144436) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1423205655862738972) (lf 131953610063926) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 1827023) (lf 778328) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 107763548586026) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 7527136372163099492404) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044900) (lf 1062957271447273480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473689) (lf 1098986069003403332) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 7084333434206809341976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668972421186) (lf 9298276025712291807322) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 1098955282677694476) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503480342) (lf 8265006121918684200988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029675210) (lf 122608834625574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1062957271447273508) (lf 8389615707) (lf 8389615707))) (node (node (lf 6641530511650192507012) (lf 16107462768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1098993765584617535) (lf 843843) (lf 843843)) (node (lf 8658034753) (lf 882803389405626418) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 1117010366271782998) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033081278475) (lf 8855446060660679245876) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1098993765584617480) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 13556842570) (lf 3326245) (lf 3326245)))) (node (node (node (lf 108861718642823) (lf 3539297) (lf 108861718642823) (lf 108861718642823)) (node (lf 11142328850567594819598) (lf 7527172385566955733016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482309) (lf 122609640030216) (lf 16443482309) (lf 16443482309)) (node (lf 13724918087124272316468) (lf 990873288056291348) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 878301993096364056) (lf 1187857) (lf 1187857)) (node (lf 2039989) (lf 8265105201110486532124) (lf 2039989) (lf 2039989)) (node (lf 12839492374438441861196) (lf 12819251250) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329366109) (lf 1098993765584617508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 963869287243235380) (lf 14429905047) (lf 14429905047)) (node (lf 13490495621) (lf 138552156323916) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 1098955282677071880) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 97863514914866) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 85771570872336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 9298059838636526469184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 666609716570521612) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162419) (lf 15838576728) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 8043699229632225706000) (lf 4362346521) (lf 4362346521)) (node (lf 130305886871693) (lf 8043744298613848326220) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 107761535320076) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 102816485367955) (lf 102265050841116) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 122605478920212) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 9932832788) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 810737553593761820) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 112162266251316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832738461) (lf 122608834773062) (lf 14832738461) (lf 14832738461)) (node (lf 1056879) (lf 1098989367538040870) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 918844288233209928) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 7084387489496965791790) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 11408850952) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 13154189380) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 8265123242996786741326) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 115458116829196) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720907) (lf 3187075) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852171301) (lf 8043591149838238384156) (lf 7852171301) (lf 7852171301)) (node (lf 12691900407449987498056) (lf 516132) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077785) (lf 909824986230177828) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268876947) (lf 12886237248) (lf 10268876947) (lf 10268876947)) (node (lf 516155) (lf 112162668904506) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 852031) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 9002920928561263624234) (lf 2023647) (lf 2023647))) (node (node (lf 6241361947) (lf 1008918479804039244) (lf 6241361947) (lf 6241361947)) (node (lf 13490503876) (lf 8855301945472603127860) (lf 13490503876) (lf 13490503876)) (node (lf 13282196226605860028488) (lf 1098987168514752520) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3391773) (lf 13288276038) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 7896017195049270280216) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698602707) (lf 14965792806) (lf 14698602707) (lf 14698602707)) (node (lf 16577880243) (lf 1098955282677825548) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 918841536031588368) (lf 5301739535) (lf 5301739535)) (node (lf 12953510069) (lf 7896107269240841109532) (lf 12953510069) (lf 12953510069)) (node (lf 9224371956382669815962) (lf 122609640030246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 945864778902454308) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 113263120072776) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 134155384815704) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 111062620389426) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084564) (lf 1117012567442522202) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291179273090748661770) (lf 8265006138411358617658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 134148203937800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 9002956974950468698186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 9150485864056349065240) (lf 131403384971407) (lf 131403384971407)) (node (lf 134155184259268) (lf 1004384090159480844) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114419) (lf 7305712375291212873748) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956877) (lf 918823944382414872) (lf 9731956877) (lf 9731956877)) (node (lf 16711688345) (lf 9150593952646429409308) (lf 16711688345) (lf 16711688345)) (node (lf 15101305051) (lf 1004423675128807474) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 134148203937828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143619751945) (lf 1008913530995081268) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 891794094777597960) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 1062947375842918450) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 9297861653864642740240) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 891789696731217932) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424567) (lf 134155183489116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 8265069165716397735952) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629901) (lf 8265123241897275113548) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 882782499758440460) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 113260167282716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553853078) (lf 12819005460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 14161436819) (lf 14161436819)) (node (lf 8389140539) (lf 123157382692916) (lf 8389140539) (lf 8389140539)) (node (lf 1826911) (lf 1004418179181199434) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 852006) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 981894680869027912) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 8265069182209072152622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 11945787400) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 9002956971651933814852) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3293523) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 129751768203276) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154611) (lf 7379535384781250838556) (lf 16443154611) (lf 16443154611)) (node (lf 67626072694811) (lf 122609640030244) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872496543863466164312) (lf 990889780730806308) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99516339658901) (lf 13691543628) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564859) (lf 136351925076026) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 15838576735) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 129753781469226) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6241361941) (lf 963883583041880142) (lf 6241361941) (lf 6241361941)) (node (lf 1646790) (lf 8855337974269622157364) (lf 1646790) (lf 1646790)) (node (lf 7315742795) (lf 1098989367538040840) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 9002956972751445442630) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064422562) (lf 9297996766251510611992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 14965571592) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056519836713138) (lf 945837291111481364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 9731956875) (lf 9731956875)) (node (lf 16711688375) (lf 9298059818845317169180) (lf 16711688375) (lf 16711688375)) (node (lf 53332555816989) (lf 1004410480452206634) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 945866977925742628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 918841538044854318) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 136352864600136) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 666609712007053320) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 11946098738) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 113813212455051) (lf 9150593969139103825978) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 129749620686856) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244331) (lf 8707854105766852788298) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143287027277828) (lf 3228009) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1974447) (lf 9150503878454858579992) (lf 1974447) (lf 1974447)) (node (lf 1098999269451923604) (lf 1004410478438940684) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 801722104512135188) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 1543675923) (lf 1543675923)) (node (lf 3959840811) (lf 98967723868206) (lf 3959840811) (lf 3959840811)) (node (lf 16980353243) (lf 1004413780731969604) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 1099008059235991588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573011789929414664) (lf 1008913531129298998) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217785703672605851654) (lf 123159932829786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 81369766199304) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 891820484265033796) (lf 3482023) (lf 3482023))) (node (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 9150666030031676768320) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080994218402152652) (lf 76971719819276) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3350935) (lf 990907372917162066) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 85772107743256) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472097464460) (lf 8855446073854818779212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 8707754992490189996044) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 3342709) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1004423673115541524) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 1098959680724205588) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496389) (lf 1135014318951071772) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362510365) (lf 105565330604086) (lf 4362510365) (lf 4362510365)) (node (lf 778319) (lf 14094426194) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 1098999263142838310) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 1008916280780783688) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 7527109350565335220276) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 891820483057057800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 1098986069003272260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 123155503644696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 9002956940865608237068) (lf 8255332435) (lf 8255332435))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 7379562406379015110684) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 134155384815652) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018101) (lf 13153894436) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516339626117) (lf 14631067738) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441222253865320480) (lf 113262583201856) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 876645) (lf 16376389748) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 990885383489945642) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829174317131) (lf 9298077846437966217268) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 851976) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 1062958370959196230) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 122609103093768) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867061) (lf 801722100888158228) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 10201096216) (lf 13892706443) (lf 13892706443)) (node (lf 1581237) (lf 9150503880653881835548) (lf 1581237) (lf 1581237)) (node (lf 68725987057741) (lf 882810542271004722) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 14764703780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 878304193998700596) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 119860458373196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 9395339272) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 134152364916786) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 5756068777307456864272) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 8043681241621995257920) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314408012) (lf 7231790286609372577804) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 120960372670546) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 9150512885654113337368) (lf 1581201) (lf 1581201)) (node (lf 48934106587159) (lf 14966423564) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664461493) (lf 882786896731209748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570224147) (lf 1080971123154092056) (lf 5570224147) (lf 5570224147)) (node (lf 8254873643) (lf 109962840309806) (lf 8254873643) (lf 8254873643)) (node (lf 139103053766813) (lf 945863679390810175) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 11945787430) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805780629) (lf 864793393975787578) (lf 10805780629) (lf 10805780629)) (node (lf 113812943986823) (lf 136354475212896) (lf 113812943986823) (lf 113812943986823)) (node (lf 6778560549) (lf 107756703219720) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 7748542345840383574084) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601153092) (lf 8043744296414825070664) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 9395552268) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 129749620686936) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1099008059235991656) (lf 155653)) (node (lf 4362346525) (lf 138548129792016) (lf 4362346525) (lf 4362346525)) (node (lf 112713566560397) (lf 9298140907827865796680) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 8707664920497642422284) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 95667980976156) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038389123694614) (lf 1099000914021089292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147507) (lf 7748542319452104507412) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094675) (lf 10940022812) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 102266661453876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890863261) (lf 1098986074036666436) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609204256988) (lf 1098986069003108390) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3959660571) (lf 918839888039215168) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 7084360467899201519662) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 129749620129800) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 115461874925636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 9150287705672744402968) (lf 15101075617) (lf 15101075617)) (node (lf 43435743043599) (lf 9298276018015710412876) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 8117477196528920117260) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474236461066) (lf 3449251) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987412517) (lf 9150368772665060474908) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 122607492284452) (lf 53332287234073) (lf 53332287234073)) (node (lf 2039929) (lf 5905891364) (lf 2039929) (lf 2039929))) (node (node (lf 10182836929063844724740) (lf 12215148598) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1423205656265392156) (lf 138550679928886) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1843297) (lf 1826904) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 111062083518506) (lf 2056415) (lf 2056415))) (node (node (lf 15944730714125) (lf 927853686511222860) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 7600923348458071916596) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 1098986069003108360) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490073) (lf 9003074065242245660740) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8043564126041450856472) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 9150666047623862812768) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 990868890815528972) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 878300893047848976) (lf 1140973579) (lf 1140973579)) (node (lf 12282388631) (lf 8855301932278463594524) (lf 12282388631) (lf 12282388631)) (node (lf 8191345281055680184474) (lf 122609103093798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 1098986069003108388) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1099000918718709842) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 882803390479368242) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979607051) (lf 9298167918430513791028) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 120952453791752) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 129755928952906) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 7896107267041817853976) (lf 11745452175) (lf 11745452175)) (node (lf 14832672917) (lf 14965997576) (lf 14832672917) (lf 14832672917)) (node (lf 13724936101522781798452) (lf 1062930883167961108) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224996691971784716) (lf 878304192119652376) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711590041) (lf 8265123215508996046876) (lf 16711590041) (lf 16711590041)) (node (lf 12839366271999406604316) (lf 14966734898) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8389566573) (lf 120952453791780) (lf 8389566573) (lf 8389566573))) (node (node (lf 7896026202252887867526) (lf 963877534721294388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15369609413) (lf 123159127523406) (lf 15369609413) (lf 15369609413)) (node (lf 1990819) (lf 81366276538376) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1062947375842787378) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 7084252365015470014480) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 8043699256020504772672) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 666609717644263436) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227955) (lf 16375513176) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 8265060158517142978576) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629957) (lf 8265105227498765598796) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194287) (lf 7748515293456293724172) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 133603213615283) (lf 105563585773596) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 1004400583371014164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896951) (lf 120956211920916) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 113261777895476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 1099000917913403462) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 14093533222) (lf 1056863) (lf 1056863))) (node (node (lf 85232590957988797898440714) (lf 927851487487967304) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7896134315035445444742) (lf 7600923345159537033262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 1062942977795899400) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 129755526299716) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335443) (lf 3162451) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 102264782405656) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 8855419053356566134862) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 9395961868) (lf 17248952557) (lf 17248952557))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852171285) (lf 8264952078723155656732) (lf 7852171285) (lf 7852171285)) (node (lf 12691792317210438467608) (lf 1564708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70926621024345) (lf 11945787428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (node (lf 516151) (lf 113262180548666) (lf 516151) (lf 516151)) (node (lf 12987084341976450662432) (lf 1564776) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 11409227818) (lf 2023615) (lf 2023615))) (node (node (lf 51129505521685) (lf 1080976073842098252) (lf 51129505521685) (lf 51129505521685)) (node (lf 13490503876) (lf 7527172400960118521908) (lf 13490503876) (lf 13490503876)) (node (lf 1925227) (lf 13556596744) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 13288407110) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 8264952076524132401176) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309215443) (lf 122604941836296) (lf 16309215443) (lf 16309215443)) (node (lf 16846315731) (lf 9003074034455920082956) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 963877532305375248) (lf 5301723147) (lf 5301723147)) (node (lf 1499317) (lf 8043681221830785957916) (lf 1499317) (lf 1499317)) (node (lf 1810525) (lf 14965997606) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 108858631045156) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 878300895061114926) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1099000919389798492) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 909824988243640370) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489084556) (lf 1080987068958376032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233316286277107722) (lf 8855301948771138011194) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 120953259130888) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 990902974870650954) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 7896125281440327368728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120960373522580) (lf 122604942032908) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980549875) (lf 97866467393556) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715085) (lf 918841536568459288) (lf 10805715085) (lf 10805715085)) (node (lf 2039961) (lf 9298167905236374257692) (lf 2039961) (lf 2039961)) (node (lf 139103322218715) (lf 105015306682418) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 1098999263142838308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945329673) (lf 1135014320561684532) (lf 48929945329673) (lf 48929945329673)) (node (lf 47834058006599) (lf 131955757547606) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 909808493555515400) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 7453376426261984362564) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 95667175669776) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 8855446067257749012544) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127590605) (lf 909804095509135372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506487) (lf 15838576744) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 10805813401) (lf 8265123208911926280208) (lf 10805813401) (lf 10805813401)) (node (lf 1062970472097464516) (lf 8855419052257054507084) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 8707745985290935238668) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 117658213859356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 9932890132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 990873288056700948) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857181) (lf 131953475846196) (lf 3959857181) (lf 3959857181)) (node (lf 794719) (lf 122609103208522) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 15838576678) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 981894683016511560) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 9150593962542034059310) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 97862440861704) (lf 16040911047) (lf 16040911047)) (node (lf 3391763) (lf 990899676335767620) (lf 3391763) (lf 3391763)))) (node (node (node (lf 872488965) (lf 3342675) (lf 872488965) (lf 872488965)) (node (lf 1315079680977813508) (lf 113259898847256) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1071978770998050958) (lf 8265123247394833252438) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 8264979100320919928860) (lf 134702322573461) (lf 134702322573461)) (node (lf 104575551798932480008470554) (lf 14965997604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710259417176) (lf 97863514603556) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10537345173) (lf 13825761358) (lf 10537345173) (lf 10537345173)) (node (lf 1564855) (lf 138550948364346) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 15839518828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 134151828045866) (lf 2105473) (lf 2105473))) (node (node (lf 6241361933) (lf 1008919572671742019) (lf 6241361933) (lf 6241361933)) (node (lf 1646788) (lf 9298059832039456702516) (lf 1646788) (lf 1646788)) (node (lf 7315742763) (lf 14093533192) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 108858631192646) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981793255562) (lf 7379562404179991855128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 14965587976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 81369766330388) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 878287699444989976) (lf 9731956871) (lf 9731956871)) (node (lf 1499289) (lf 7896125283639350624284) (lf 1499289) (lf 1499289)) (node (lf 68725718605901) (lf 11409285162) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 1062960569982205988) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 963877534318641198) (lf 10268893319) (lf 10268893319)) (node (lf 11953940561512800755778) (lf 138551887888456) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 76968229961736) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 120958225186866) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 9298167921729048674362) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630630988) (lf 134148204068872) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260715) (lf 1062960569982451786) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 12953444497) (lf 9298077831044803428376) (lf 12953444497) (lf 12953444497)) (node (lf 134155184144532) (lf 1004413776973873164) (lf 134155184144532) (lf 134155184144532)) (node (lf 16712114405) (lf 7305793440084505690132) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 981891931351760920) (lf 1812111379) (lf 1812111379)) (node (lf 3959840795) (lf 100067235512366) (lf 3959840795) (lf 3959840795)) (node (lf 14832853149) (lf 13154902084) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 909820588183601190) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330573015638421454856) (lf 1080971125167358006) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 98531217821732469624815622) (lf 131956025983066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 990873288056143880) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 8707755023276515573828) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 9298276011418640646208) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416012) (lf 76972793561100) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3375425) (lf 120953259130968) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 6862891440528599253016) (lf 10805780625) (lf 10805780625)) (node (lf 8707854107422429315212) (lf 9150593979034708475980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 9002902897670079692812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 3557187621) (lf 136349911810076) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882121) (lf 105013293416468) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 990873288862040084) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 11678277678) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389140533) (lf 109963377180726) (lf 8389140533) (lf 8389140533)) (node (lf 1843423) (lf 14093639762) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 134148204068902) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1080973874818842696) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 8264979113515059462196) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 13153894408) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 990899677141106756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 131951596797976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63228026216531) (lf 8855446081551400173658) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 990868890010189836) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095555379338) (lf 3539327) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 30239992635415) (lf 7527136358968959959068) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 122606955348006) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754200477940) (lf 945863679390810148) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537312389) (lf 15033720928) (lf 10537312389) (lf 10537312389)) (node (lf 1581217) (lf 117660629778496) (lf 1581217) (lf 1581217)) (node (lf 942181) (lf 122609640079442) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 1062942977796407338) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 1008923975214694486) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 8265105214304626065460) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726091) (lf 15838576648) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 1098987168515031110) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 8855301930079440338968) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400389) (lf 1564680) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681444) (lf 882786895388786708) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 13087473688) (lf 11745222791) (lf 11745222791)) (node (lf 12953493657) (lf 9298077833243826683932) (lf 12953493657) (lf 12953493657)) (node (lf 53332555702301) (lf 1004410480989077554) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 852004) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 900827139937992756) (lf 14429642899) (lf 14429642899)) (node (lf 11953940561512599404548) (lf 123158993305676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 945832893064773640) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 945853784188928050) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 188431) (lf 83572547584016) (lf 188431) (lf 188431)) (node (lf 8043708269824413548682) (lf 8265042170506912530496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788191944845590604) (lf 7305577262904345001996) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440943) (lf 14093713490) (lf 3440943) (lf 3440943)))) (node (node (node (lf 5033287691) (lf 3195245) (lf 5033287691) (lf 5033287691)) (node (lf 1974465) (lf 8265105198911463276568) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 1004418175020449804) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 882786897804951572) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570256915) (lf 1116982327987077144) (lf 5570256915) (lf 5570256915)) (node (lf 67623924883483) (lf 123156980039726) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101305037) (lf 1004418178778546244) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606975724) (lf 97862440861734) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87971199107220) (lf 963877535123947578) (lf 87971199107220) (lf 87971199107220)) (node (lf 127008023060679) (lf 138553498501216) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 108856349065224) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 909834882774548548) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 119856431841296) (lf 1564815) (lf 1564815)) (node (lf 12249052438445024641036) (lf 8265105225299742343240) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211051) (lf 76971719835660) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 134148204068952) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 8264952072126085890064) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629963) (lf 9150593976835685220424) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194347) (lf 7305793435686459179020) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 30240126951443) (lf 98966515908636) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 105013292859412) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 909808495569223700) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 105565196386356) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218653) (lf 1099000917779185732) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 13288128550) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 918841539252813888) (lf 6107144219) (lf 6107144219)) (node (lf 127007486173319) (lf 7379508373079091216430) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449944167) (lf 134148203511816) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 13154058308) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 8265006124671490523280) (lf 9297861658262689251352) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12322920488879339946054) (lf 8265105228598277226574) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200723048) (lf 8707773006888699510796) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474035109892) (lf 3506553) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 7379508363183486566428) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769369) (lf 122608700391460) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621122665) (lf 11408850980) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 12483584058) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 105565599039546) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 14764728412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056383) (lf 909820589123387434) (lf 2056383) (lf 2056383))) (node (node (lf 51129237069845) (lf 963882483530252364) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729259970569) (lf 7896071253637961613364) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 13288128520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522841) (lf 8707773038774536716358) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 7084360455804573614104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 9298276029010826690656) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 8707854071681992327180) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 878301992559493136) (lf 1140973575) (lf 1140973575)) (node (lf 16577388723) (lf 9150449837458353291292) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956933029675162) (lf 1564710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 909835981346619428) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910035) (lf 16644333688) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 138551351017536) (lf 614467) (lf 614467)) (node (lf 876579) (lf 122610311200856) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 8707746006181656166450) (lf 8657969217) (lf 8657969217))) (node (node (lf 720662262378037388) (lf 1135024766928781398) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385855918146) (lf 8265006136212335362102) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 6980042760) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 134153975529546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 8043681219631762702360) (lf 16040452267) (lf 16040452267)) (node (lf 16443482261) (lf 12818645000) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250566708) (lf 93468420816916) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224996691971784712) (lf 900809545872900120) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581209) (lf 9150566931048665137180) (lf 1581209) (lf 1581209)) (node (lf 12839492372788972978204) (lf 1004418177570586674) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389566557) (lf 6980042788) (lf 8389566557) (lf 8389566557))) (node (node (lf 1253401) (lf 981883685752750132) (lf 1253401) (lf 1253401)) (node (lf 13758931077) (lf 131955220676686) (lf 13758931077) (lf 13758931077)) (node (lf 8929278100447367282850) (lf 801722100888010760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 990889781536456754) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 7526974222785304559632) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 9150503900445091135552) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091621) (lf 8707529812508821061644) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 14764802140) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 4362346513) (lf 9298077826646756917264) (lf 4362346513) (lf 4362346513)) (node (lf 121509793800333) (lf 9150548943038434689100) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 882782498684698636) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 109961632350236) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 1004410478975811604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 9932963860) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 12013756563) (lf 12013756563)) (node (lf 4362559541) (lf 117659824472116) (lf 4362559541) (lf 4362559541)) (node (lf 139103053652125) (lf 13556768842) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007727) (lf 720934) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 963880282359513160) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 8043645202929371578414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798663) (lf 882803388063301640) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 134153572876356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 9150566958536455831630) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 120955675049996) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 778276) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 945853783786012708) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312403) (lf 13423108168) (lf 10537312403) (lf 10537312403)) (node (lf 516143) (lf 123157785346106) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 852063) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958111) (lf 120957688315946) (lf 1958111) (lf 1958111))) (node (node (lf 1946329101) (lf 1117004870861127756) (lf 1946329101) (lf 1946329101)) (node (lf 13490503876) (lf 7896107282434980642868) (lf 13490503876) (lf 13490503876)) (node (lf 7449976939) (lf 945866977925742600) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 129755660517446) (lf 3408159) (lf 3408159)))) (node (node (node (lf 107762072780933) (lf 3244381) (lf 107762072780933) (lf 107762072780933)) (node (lf 129205167022219) (lf 7084369463003828371480) (lf 129205167022219) (lf 129205167022219)) (node (lf 14430134419) (lf 105013292728328) (lf 14430134419) (lf 14430134419)) (node (lf 16846315699) (lf 891794094777729044) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 1008913528579162128) (lf 5301723143) (lf 5301723143)) (node (lf 1581239) (lf 8265042150715703230492) (lf 1581239) (lf 1581239)) (node (lf 53332555817037) (lf 122610311200806) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 1098987168514752548) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 878301994572759086) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 123158724870216) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 134153237332072) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 9002920932959310135346) (lf 17249050849) (lf 17249050849))) (node (node (lf 990878240020267148) (lf 1117015863829921888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291233317385788735498) (lf 9150449853951027707962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930667) (lf 1062970465587003400) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 1062960569982320714) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581231) (lf 8043699234030272217112) (lf 1581231) (lf 1581231)) (node (lf 134155184259220) (lf 122604942049292) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104664576181) (lf 7748434233061047418900) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87970662170764) (lf 927848735823216664) (lf 87970662170764) (lf 87970662170764)) (node (lf 1116998272919437464) (lf 9150666010240467468316) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709890977949) (lf 1062972119552196658) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 129749620686884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48930482233353) (lf 918841538581725238) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630687948871) (lf 136353804124246) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 9932275720) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 98965710602256) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 9150593972437638709312) (lf 51132458688525) (lf 51132458688525)) (node (lf 9298240007368016167116) (lf 9395535884) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522871) (lf 16375513192) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 9298140877041540218896) (lf 10805813393) (lf 10805813393)) (node (lf 990904631520952460) (lf 9150566957436944203852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 9002893890470824935436) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 119857237147676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287348809) (lf 14966489108) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 81370840498196) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 8389091381) (lf 136351522422836) (lf 8389091381) (lf 8389091381)) (node (lf 778331) (lf 111063493050442) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 16375513126) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 1008916278633300040) (lf 12550627475) (lf 12550627475)) (node (lf 48933166964805) (lf 7084369478396991160372) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 97863514603528) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 107759119564868) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 1315106070263537698) (lf 117657945423896) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1071978770998018190) (lf 9150566962934502342742) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896979) (lf 945832894541742092) (lf 7986896979) (lf 7986896979))) (node (node (lf 702640716170477700) (lf 3408255) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154581) (lf 8855274910680699322396) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608357357961242) (lf 122610311200804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199448) (lf 891820483057057828) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10268876933) (lf 14362632278) (lf 10268876933) (lf 10268876933)) (node (lf 1564847) (lf 109964048269376) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 16376127604) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 990885382684606506) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 8043699249423435006004) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 720904) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 1062958370959065158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 7600923333064909127704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787653) (lf 122607492284424) (lf 14832787653) (lf 14832787653)) (node (lf 68727597867123) (lf 81370840072212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 10200834072) (lf 13892722831) (lf 13892722831)) (node (lf 2039991) (lf 8043699236229295472668) (lf 2039991) (lf 2039991)) (node (lf 51133398229021) (lf 14966669354) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 14093533220) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 1008913530592428078) (lf 12282175639) (lf 12282175639)) (node (lf 11953832472922519257092) (lf 113263388508236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 801717702841434120) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 11946229810) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 1117024662070427760) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 9298276008120105762874) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 666609713080860684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 9003074068540780544074) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1812045835) (lf 3309929) (lf 1812045835) (lf 1812045835)) (node (lf 16174817455) (lf 8043708241229526974488) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 12818939916) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 107762072190996) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422724115) (lf 1008895936929988632) (lf 3422724115) (lf 3422724115)) (node (lf 8254873651) (lf 102266258800686) (lf 8254873651) (lf 8254873651)) (node (lf 139103053766861) (lf 13154115652) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224653533) (lf 11408850982) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330573015638421438472) (lf 1116999922186387510) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 118211393167559) (lf 138553095848026) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564549) (lf 81370839941128) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 9002902928456405270596) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 109960827043856) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 1062926485121433612) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440961) (lf 1062970465587003480) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 12953329817) (lf 7084252369413516525592) (lf 12953329817) (lf 12953329817)) (node (lf 1062970472097415308) (lf 9298167931624653324364) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084186217) (lf 111060070252556) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3277175) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3557187605) (lf 138548935098396) (lf 3557187605) (lf 3557187605)) (node (lf 48934106505241) (lf 1099000914557960212) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781943) (lf 8707854076080038838292) (lf 16577781943) (lf 16577781943))) (node (node (lf 83417800140907063963435012) (lf 12080021539) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389140509) (lf 112162400469046) (lf 8389140509) (lf 8389140509)) (node (lf 1827035) (lf 14966997074) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 1099008059235991590) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 1117002669690388552) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 8855274923874838855732) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 107758045659144) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 8707854102468317904964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 136349643374616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033618214931) (lf 9150593986731289870426) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 76972793987084) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095354028164) (lf 1335363) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258023) (lf 7896071240443822080028) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 122607492284454) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 107758045659172) (lf 2056315) (lf 2056315))) (node (node (lf 12147990677) (lf 15033983072) (lf 12147990677) (lf 12147990677)) (node (lf 2105537) (lf 119859653066816) (lf 2105537) (lf 2105537)) (node (lf 876647) (lf 1004423677276291154) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 9003074050948594499626) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 1008923970718318659) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829040082955) (lf 8265123228703135580212) (lf 58829040082955) (lf 58829040082955)) (node (lf 15906726059) (lf 16375513096) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 13556711498) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 9150449835259330035736) (lf 61026049810471) (lf 61026049810471)) (node (lf 14161584277) (lf 778248) (lf 14161584277) (lf 14161584277)) (node (lf 112434676557187077582389300) (lf 9932423188) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 13892706439) (lf 13892706439)) (node (lf 16711688373) (lf 9150512887853136592924) (lf 16711688373) (lf 16711688373)) (node (lf 68725987057693) (lf 1004411580500721714) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615733) (lf 15838576676) (lf 8389615733) (lf 8389615733))) (node (node (lf 12282159239) (lf 918841538447507508) (lf 12282159239) (lf 12282159239)) (node (lf 13758963909) (lf 131955086458956) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 990868890009567240) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9002956961756329164850) (lf 3162371) (lf 3162371))) (node (node (lf 516119) (lf 7084234350616960499728) (lf 516119) (lf 516119)) (node (lf 8634004080183119200394) (lf 8855337980866691924032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314358860) (lf 81373255860236) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3506479) (lf 14764703832) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2885902347) (lf 3244397) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 9150548914451132366872) (lf 1974417) (lf 1974417)) (node (lf 48934106488855) (lf 122604942458892) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 7453376399873705295892) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570453523) (lf 1116999920173121560) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 136351119769646) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 122608700555332) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 13153894438) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 136355548954736) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 294920) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 8117477227315245695044) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285601153036) (lf 9150548940839411433544) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211047) (lf 1098955282677284876) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 1099008059235991640) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p29796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71a886c66306b6202444c510b81ee1f4a884c26501160952883c79d113144162f085e70acd037611986cf0d920a6206cc0dd01b200c21adc34306b5440e28a87490a5114ce27f8532a20343e431750ff8d9a13ec37f50fd8d9e0c1a296c5150a5943ee73081af1bf943e630486070acd43de42d88a3914a228a6bacd75036606d46a94d759aea06bc6af4e2987d20fdc71450f58e321c8437d47d38686011409287d306b543ce1a8834b08e143b68768a9ca1e3148434e837d092543be1a785c90acd43b65a28311166543ae02487c6a1d31474110874f0a650c261998308a1cf088429947d98fe61f62872c71b0b721c02871c6cf061141fe3a6907ea1c3169c86fc06f21bb21dc3bec8550ef9436e0648262857f164431c82bf0a92090c3b8886ca1b3085c28790d486170ccc18550d786661b3c18550d5832607327dac5c90126095a7b9c6150c22159a713c22d00f2092229bc7590a6d385670a8f9707423dca70ac3a707363ed2708c4a917f9308e250849b093e301a60dcc1b184638441f48e469847306c61183e71c2938961d3856d06b5308e1f68c1b9c4e38941f98e08982b305461184d11835434e0ac84909f3f0fbc1f58f9ea1a307940f7817ca19f0ccc3218647060d4336116808104910d762b9835c9013215440450758f3604923cec8550f391f6e1a183f50362411c83a87d390161e7e3f9879e8f930fcc1fa8d608f1f1d6c29a46bf8ea21c020bfc2110e8a1454301832f01920bc442b885d116a22343d687db11661e3c44590cb04c6039407386250c4e09142c6805700f200d42da856904921f5c3e98855113a1dac43387c900261524121814f0d1a078c38a817f0d7e0c2a865c603065e032413050c98a2a1d1429550c78ae21b942ee50c58aea16d4116807920c2091c861d03b0f7143061a685230a420e4a85bc75b216d42fe0b68124a17b09b404680e107bd42ee04082468fc722ac3f150b996ba174c5be50b78a3a089429b50b5843a42ce06b80eea163044c22a42c1865a0b02857c7791005420e1949082a15b00ec1ac50ab869a017c0708392a1533e1c1fb8e2ca14f02241ee50a5832a06441ee50a3916a1f6a850c1eb03fa03ba84fc5150a5606dc42c87ab915e1eaa820c7450a2a180421686272082208284ec6cb0d92159a84dc4d316b503062e08618817b02f400b80c0a13302241ef5091a1323e348488f78a13342641f583e91c6542667e283f71c3d425e6de83e91b59425636684fb0e01424e0c384b8a1230fc41f48e0a886b148c0708434a11f02241f0508d8da21144263508ba1163e341fa8e32a1170fcc1fc8e0aa11338bc7f483f71f11421e28a8213210614ac842c7fb10bf218442f508384260cea840c3330dae41fe3038732a0fb14742808532a0f7147c19986d90e6541e60268368a0ef19cc37f41d18ca2044c14a41cf839e07940e85075854e03dc093423b8ade08ea839c59300ba0dd2838c23920df01b4836c7bb0ef322b43bc506b82ce01ba834c6cf0e65419e43f87bca0cb1b8c1fc85dc86ab0d0c1aa50638dc61992830c229007e08f282fc5b30bb14176114905b855608f282cc34306b9415e2da85d8a0ab1b942ed50538bba4146402887f913a21fa827c2ab209b1b94332476d90121db4825c7c104711da63b488970cc9205640a88ab1001412640a88ab0f71411e2bb804506b9411607c8126a07f15e4157823ca07b1a840b18490a073049c3cdc7bf110a1e6a818c04b06d1409e0a6868702ea29de35a8a458f4a218445348178d9a131a3e3c087016d1c1628e85368bbf0d3c38245db8bbe14ec2ed47c58f8a05ec0a147c5806607fc0bc81428ec716cc1f685dc8e0b172404983de87971b5c18341058a7e1692081c143004e00cc07680b68067041408181fe800f030c07180cb00ce03240039027207200e481e80370066394405d8089010a03040e2845f026a32c47688edb1dae13142588a77086a2912004d03f0f89001e06480cb01c600e401b90271ca240c481c80390012000c38283e5080a3b442d983cb102e1d8c3e380071d4510d630b84348e0b00cc23485cd018202ec0e280890e063b6c77087051da1410e291861708711c1637283ed16c51c0e38187170e0940ae0308030a02708cc15a90128f9b148c21a47718ee21f32408c85510211f3e81587cea08322d4443480d915620523b0c7611019001e00380010b1a090281fc8ab10dd40f62088edea07722ac3e75039807600e475d503782b207fa418c769106140d62c5837290e31d8c43850338b4e150432e503180723b723f3c7690fcd40be40c889d105d40b640a902b915621ea814c8ad0f8d409e01c80351bdd409639f86b0a04722ac3e247e58fca408644e87d2a03f16342d340e981d2407642e901b911a1e3a2fcc15d02c200c22fac5f90a9a17d20afc15f02b600c280cc15502a600c280bc6cd032a131a3bac0c901cd1dce30187450a2e0324108852b10ae21743ba877310861e3c44584b901ca0fc431250158562041c14a5013820e191c14a501183ce07bc0e64c0f94e6307424d8c0ea01f06440ca83e0a01b07a40f881cc9b530e641d383a31b5108e61148238a0171c7c38b819306110d5e1a18356a013402480580350072375a805d0091aca00fc6a95009806e00f40218d54a00f401c72083f51fed401e1fb83f31c79) (ReplayFast.packedGroup 6 0x46ee1dc91b98c0a10aa8dbc6d3061246d63258732a367181413051b1843243528d7c5a7235b21c43dd51ab8ff6217c29651a98082029a36bc6d70615469e22584c70e4212428d2c74f0a65468e06486032115468606480e4a33f137c8cec73b0a55466e3ac853484a716fc12950378a4240da8ccc35f0829465e1af83b4a32b20e424145078e9e141a282c5052327086c298519180d2039a3c1c8710f05463e070826ca31b06548aa518ba1a245428c4c217016642ca897d12f0c49461e1088069094a4616296911502e9460e05a813d039146063a785030a5d45fe1db842aa2fb1d3c2819132a2f71f0c4055179a03a14b28bbc6c7077212e28bac0d1085945ce36c84caa2e31a3c0a88482a27b180489e516f819610b41d08626a2db012405c516b8cda1bea8b4c35f0759459e0f481f702f945961bc8566a2c70f442625161829a05d28afc195099145760f880eea2b7061c26c91598d8612e28abc21b0a0214c28aac3d10991454e83385dca2a3085409a81c8a29f0dac1d6514d8436141429a514b89fa14d28a4c19f0db21322314c377086e1ca424946238c521c2c311514784461c128a2c35f083d450e3c887faa283148422590168a0f141c896513f8bda19e437d513d819610aa89dd01b01cd44e64428626a26f022405f51358ffa2242899c2230a6944c61118532a25f44a4296512d843614d23d2c7a50ff544ae295912990be223a844d08901cd449e410878aa24b422431351239062201a86dd11f217f407407350bd84421c123ecc7d90f6542ee3b78856a15b022c04987cca13f1dac3d840e981d2447a849c1e310d1422e072862521131e4c44850878c1610da83fc577221941de10a9112a0e302bc01850658c1618ba831c37709254176361888ca09f032c073503f8e76137c29450358226194414b417f866605fa081c049020540ce2b590328ee7133c3b942bf84560afa813c207213d3e7e1a790bc9c4b00e483848bd8942409a45dc037217d22e62b89062916f15e482748b58ae24192459c329210d22be84590888a67147429948ad87e23e7a455c03b1c492296365907e913f0cbc86d478f8a3a1e3a1aec34306b922761a190ac8fb701143ed48978b6e42ea446c5172125222e1a2903490c3010c81f48558af2417211dc2290475212634a86bc8fff1d2c83b4235845208d219dc329067509861978260849308b41244247845a091a1e7c347079d14ae28a852a86eb0d141ba42c3865a0b0a121c22b048508fe115823e848308ac1204263865e098a11bc229046d08f6114823c851308bc144435986860d62223c349088d0dce1a2837288870d2422144458692111225ac517096912e628b84b88857146c21547a98ffe1ea23fec7ff0ff91fbe3ff87ee8fc31ffc3f047a78ffe1e9a3c9c7ff0f25078e43081e29053218441447f390c221223c8c8610f211e9643087a480271fcc00947c38fe61f0a3c4c7f30f111dfe3f9877e8ed721543b5485390aa214a3c3c8550f0d20ce42a8832910b22344454827911a209a41cc8a5107104064578100908b22bc422481f915e207a432c8b510c91dbe45a876e908722d44214837916a20da410c8b510411fa645a87e88d232214348486d910a225a428c88510a1210644288408fe322143f8418d913a0632427c89d109d206644e88188f0b22743c2483f915a20fa3dac8ab0f691d7e455875e905b22ac4164715917a1c52435c8b70e2921a645d871490cf22e438a486591661c52348c89f0d21152643485488f6f219c2a447b590ca15223d9c86d0a911ec6435854883c71ed40f147ad8f66078a3d4c7b703c51e563d881e28edf1eb40f1418d8f520632080c7950201004e3b780128ed71dac00947678ece004a3b2c76500251d7e3af8012a243107c1f0505b845215c482d44b78a2e12da240c5190901121628c84848907146424144298a3610a2213c51b084d10b628d842c87930d1c1e443cd868e0f321e3c347078d11261a484488a53145429445278a2a149a884c2312211440e1099102a1fb0ccc87e48178a3e205a29bc51d0a6d439e28e90e6a1cb1c8c87250d38a42434a877c23121dd438e19990e2a1b302cc86c511f8422432288ec749210543362db90cca14b0d3c85250a7869e429a858c6512161423e1a7908ea08f0d0c823511b8aea418288cc21b20f942661a79098a0e70d148395079869641e2818c34b2061423628f908c87970ccc1e5501789f6405a136c33704d910e6291843884a308c4128425584620952129c23104a50da61a583688987147c26143e3869e0f8a1eec34f07b90f6e1a783daa02b08cc80a44338a4610ca218c523086110de291843685930cd4164430d86660c32183c333060d0c16199830484af08c412b429184660a4214ac233052911561a8845487230d341c844958a421252249c521092512462908490853308cc14c429384660a4a14bc233052d0966118825887270d341c9438f869a0e3a1c5c34d07150e361a6838c87bf0d3c1ef43e1869e0f82246c5210919123e290848e8997147c26544c78a3e131a262c51f0989132628f84c8a01f0d3c80745318a3a14c2297c51d0a5d14d628e85349f6b08c47da503d8a4240f20e8c23303a1445e0b8911590b61e8645287a0a22704d40be47af8f5e078a888c0f90fa520ee430883a8fd722943f5510f8326)) (q (ReplayFast.packedGroup 6 0x22dc93d905a864f006401380be80fb33d49819301008e4aac64983271a360abc11e87b9105a03e403e86330a32111a193c3271a6d01f6157807c864f0ccc19a864705660a4a03ec23d0c6603e41a48cc704560c9c3dc87c10f7e20b43ce886d088e112482281250cc619942508687029a1b0c26c818704021cdc35a88bd114e015c3f981e30ebe01f425c530b8c664132981c333066a4c0a984d2bb11354c1e2a7855d0bed4c1602b806ea6030ccc19a930126070ac49045301992633d4154804704761f04404834311563172847c40b211d22d62da88b4a5ff12c41e65067a0ce176297ec5d925f74b6444152f9866e0cc414052f780da43742d252f58aea4bce01c8238a5430bcc95052f18b161692643d2950fae1e1c94b4c4f8086321c62752ef81f2049295ec6e925794bb601d835b215e01b2408c8110f614bae400835aa5d31da440747d98b6e1f6486652e78aaa17da972c7eb0f294b8e2a585550be529160a69243148a05c2970c5bd21314b7e2ae8680a5bb059c94352db808e4ad266dc333066a341494c8cdaa5b31f0c11c52d7a3ae08e212cc5c90126096296ad27b11714b4e8d685a4a5a316d43da5241a59e30349208a6c990f00e401b8c86a59f11dc6078499094229c28b2c7e922c94b361d99078a597441c45d52bf8ad60a9c95f52c99062203a963c56f235e08ea962c56b0b4e21d4436865d09b6135461f52c3a0da08e2960c51b01a2078a944c0f705464a2295fc635256129ae0b68a6a9a9f15e46a7508f8b7a423a95ec575047a419c3b152bb8f8608f295cc07b256f1f043c380a6a56b475c11e52b3810216dc1e652b18d56198a957c319164d4ab63df886d0cbd4aae19983352553044c3288298a54f21fc2eb52a5846a4a4405152a388220da2950c003000a09243f28288a53f1f8438a529d86660cdc945529b86660cdc12952998c8e0a4a94bc079014d4a5617992938b6a389a948c7850f794a3e1d2835aa51b1aac58b528b810e0942944c1250f3608ea943c6a505dd4a16021812525071e6c11e5281808e30ea93fc63f01fe111a93ec23d0cc649ee43687bea4f3180c312524b8942492a362c32b0d8a219293bd27717420c4c5cc5277862e0c745e452758ffa1c52939c0470eda0d528dac64f236949c60218234a4df1604818526d8cda19e47b9526b8e32124a934c2230a6d46e606891b8a4cf05640be51d18dd6474445841d390be1fcc29581d30971483e10880cb241e14b2932c0b3042e0732931c06f24c341b411e525f80ae00ec03790af06ad40ae0ff810d205549760cf86d9098d445610680692229496e06980d500614966280912d8eaa44b2281c74f0a05450e8a1833a8f1f08943c752578d3e0b2292ac73b09a214aa929c4cf07723f02928c7fd2239493e3aa8704a3b708448ed524d842214b2925c14d0d0e1202924c7c30f6538461418655057130ee2bd835a8fdf1fbc4314a7da1722de2161c14b0d120b0a534cc23150629a424e8a7c9847308c7088c3a94ff2dec5a784a91475299653f8a649bc706cc0da8de2a48f491c5bb84d3153d491e26884df152d29fe2528a7e892b058c24a5185841a4612532d24517fe129c53252458932126c5354a7f8946125c53f52438d0e1ac27e9c18f038d3dfe60d88ad1efe0fdc7e95241894e303a086c111021a07fa91fcfcf1c820fac7cc523d8ba62e0a574c4db09ba133c574523b9482174c51e52398896123291bc13f038d401e8038f94a46b1d0410684a7230948ce199819303fd48c60c9830aa45f142c05a8367083d444e03491cca0e308548389112a417142c8c1920b006147a612a860f23d148b630b80e1086d47f60a891fca457021c914c5bf04a9489e0c990e2a1ab086c86a5225841e432c3a390a322cb1fd419d515583e24424185445186be142436683d122aa44fc261841503e211442f291650865488e1018739013a47528cfc09d0406467c910d01d01c9487e0a8868f03c61fb4160521d825604dc01847ad8f5a03920b4c2110a2a039c3c5901b0ede21740b4852ca437112c24850bb8a2a126c0a690bb0a5948469088199052148662be8680a42f015c121521583ee0b22909c06902e948460e8921105252bae9098aeb09c23072909c4df09b62b6a908c64f098d483e215920d904e2172905c18f025e0722904c1070521481e0b18492a40b056424943d787ae112c901c721098d48061a8834f098947fe0c981caa0e3142c0f7815502a645448c19070a3fb1a3c16043d78896131424883d70bf147e61eb819d099146561e891f8904b465441251fb8f5220aa8fcc7170e3613248fbc1f10f9947d602480b6a3e7056483151f18f12202a8f7c24900ae1dac3eb51ed90e2200a8cdc21b233546de19991b6a3d71e843fb833aa3d317243e651558d9a45528a5c2250eb6452a8f3c45f0769479611191a4a3c709fc2fa51e19072216a8efc37b00c5140e2818534a34314ac80e91a0a3bb211442c507d84361d6483e51db819603928ecc509083d475e8bd835aa3ab174c8d151d3906e215c296464b8c961a8a8e8c85f0a55473e0c78191006147360a58174a39706540e647ada0361eb28e4c8451045471e0c990d6a38b063c09781caa22b14b488a8176902b20541ad477383161b1c3b951c38e321c8438051c18f12220a8dfd0ff08c2072a8dec6990e65) (ReplayFast.packedGroup 6 0x440a614d1f106b111063af84410f690a1e1438c96980f2b6c2698c1c95a32b442698c068f131474290851f187e30dc60b849706be300a143c7891a520a1c6888c2907de34c438e872b0d7a3494631c45f0a3a148489484b118c62ffc1af8c0f183a04d42698ada98c70ea463151298a3a148428f8c3f182e30dc1af849717fd30a66948789050e34441f7845f1a6230a428e85210a3e352c6a284b1225230d49c98c12a253148428f849909462fec1af8c0a97ff1474290851f1806301c5ff924509a604d45684cc58b1a3312858d1fb08553436414842a98e3032c108917901cd29e62c68cc0850f1e2453c8cf31a6201ec1a38c59006a330467f83a91a0e1aac2b585210a3e08ac2c680570b4e21bc43a90230ebe21b499d846b06a242c49bd8cdd0c620a1c3314a798e561e2438e86bd1a5234c46388a7918531aac6924a79808215b49c0880310e230a453c4c719a6231c42c68cd098e334c46a583a3008215b49c08801101a3464894880310e21d841a1872b0e3a1af4290851f14f211ac9bd855718e20d448588cf1045e1ed4668836b0a3a147c83993a509320f041d88c0098e3148429193331a1930a62b685410b1a334423580410a42147c1a890b12702201c4368663197e0a946504a7987ea01042b68343012e148428f8c711a32352c9c08801101a44a42358351216233c411787b514f2105c60b4a798a3a148429183c1186630a4269849b15be04d453c537b8a42147c9bd51298a42147c2a2863125fe4dec6a24c71808215b49c0880710da31c42354cb9820e0a5a638c56d0a42147c1a890b102121154318855d0a9e197433186dd0dc632e41528cef18e233a265cc56d197232d4638c3a318e1351e2c68cce992332442934c9b8b7e17c2648d1290c491e266988d47193632441f7807b27521174647856d00821e249c053a99936025c0f681f503923264258851f275141862b79060a64312c499053ad85e643329d5c647020e0ad414b4d4788d234c46a38ca7196e32a42b6804107ea4e0403d878990161e240da80a69a8f34c42348461012e07b40fa851f039a351c67e8cf31a0212c49d4c1b5152d351e01f856f27520d6c9c083a31a8d4ea601f856f0ed94e9e2a283cca74b01742c98372a74718cc54090448ecf20c43b353a1841a1d04294939fa1ee1ad29cec14d041a126c39d91170a514e6e10681710f424e6642d852ca72f1e7c09043c78b660fb425883c68ed31da440352e78a964b9a554cbb91552134c5db539587d641629c9c35f093a30029c8c4670df94e3e28f8523271b024c2e483e2a717191c14b4423884a108c8495389803e02da53cc51d0a4629e253dc0cd019e1d7a53cca79093229ea941d283023d4e1e290851f26f14e16290851f0a460e2c1c68555003e0f8a9c1c2c905dd4e061fa9058a6ff19f437f4a81a20e1992512c1ed03ea147c54084d3144a4dde09f81caa36703448d94c118a42147c60584d118214dc69bc8472a6df148428f84d109be2b82993c4ad107e200a89cc1c5017931ae635833a99071d1488f8c75a252189a635d1390ff1308e96180728d5b1a9428e8521094e308a0b7cc830ada4dbc63f8c6b26ee0d6c2e6880b100621c43bf88012046313464186ad18de163402b82410b4a01bc03680c90c0605bc8454c6b98d64c9c641936f0ada4dc443b880906aa0f949ba8c7508ce3202993cc7f19063214355932698fb148428f86310c6631f49bdc10908a94c9e1a1937110ee20244558c4c98d731ac6414c718b42186c2f84c6b98d601149b7856d06b6200c438937118d601149b7856d06b6202c3e1879f18e20a6c9938c6c98e331fc6358c7126f614742908125094e4df62508bbca6f731ac1548c6c98e3148428f80f101f203dc63e8c710ca211529bcc35121614dde0238c6ca6eb147c29193738b7a0f6a9b8c56d18de16342d3936f874e313263ac3e707ea31d29b6c687029a1d0c19d87f70f4220e4451817509060e8435a536b8db2067c1855369863e0c645285367894e136c35890f70a5141a63a69068a3db47b42d2515d83ca4572958c56b25614d96111924e888f1e7441981250942111a9b1c05d04814bfe03d83ef25fd4d86949903b26bf1ee411c535d8f0e412a9adc55d04ad4d663a986bd26af1ca431752b78af20aac95b823ca6ab16fc2fb53538b7e17ca9a8c56f04714d3e15481af207340e411e534d8b7a0f7a9a5c5c907c146b68d68238a693019404f534780f60fc40515345869203f403b875ea687163402b8240a683162c1d0805906e54cfe156930b035e22643ce9044a67b1b3c37e533b8b1a485a99cc58b0742169a964d2c908894cde83a911aa66b0244049830a892b1a8424a5333876a0e2a992c03f007235623f3c0ff053a0a24992823c8fab010c17980f704921f5481d87e70f720a2429e823ca66340a43dd532f9a420e8c696532d8e9214aa995c3190cc94ca62bd9327808e08f2992c7e30f714c8607f9320a64715ec0238238a64318fc224531f82da01ba98ec01105114c6e2be840b263316f42fb531786262c1a98ac7fd11514c4e3a186b1262322a43fe833aa61f1d0c19d530d863e2cd2980c4b10891346e3b8880a80fb01f46564d058ebe1e5a66dd023048101f6141807d0af615e466d82b31a09324e00c8027017522f600f80ba916f006401380b8914f))) (q (q (ReplayFast.packedGroup 6 0x1e6611488612186225a38ac35f017508fe156823e8b0f1e6c0924543a5a608f217dc043269d05be2c68c5505f605bc154912885f7163429c8c97225200e417d8cd12096150c40488ab08d229e217dd129055605be2c6816f199908fe0d986e7274505be2c6858719a205bc53c823f225105be17d858d0b0e3344355816f0e561c7435e8715192e04e423287988e2b0bec2c6858719a21aac0b7872b0e3a1af438a82e108ae1e6628e8a83144a351a38ac58d0b0e334435585390a82198c44c879d199603e445d8c5485f71c542c682fb19961cac38e85870d7a3344355816f0e4a147c1438c9718de44a409f823f14f211949bd8d470dfe33142588c6315ce1384621423f8d5614e42a0823e85f716342c38cd10d5614e42a08715192e44a422f82fa8e2b163438a45878b1a161c3cc871527491e662c387b122511de63bc87988f63163462a83a90a7200e411e87c10f3a1df4037800d274a049602181248e2b05b462a458794f214e42c391288d4f20142d0c87f0ba9161e02383a325690bee53c823f808e44320b7c6550b1a1c7439586bd251a333207dc2871a6205bc2c68c6f1a6205bc2c68cb70b1633442c485870a82150c2c2853f0b42325c28f908f198a08fc2b78229270e144c6258ccb198632f486080810556014462a823700721ee43e087bf0ed640ec3be886d01f603f4866824700de01b417d80c904121ea438a86a70cc508fe0248d310b1a162c66885430b0a15bc0438cc32182014462a82ab007208f43e0877d101201b407180bb082222ac53c416f9a6216842b78c970562041c9c38cb7050e1c9438e851f02de32146a28049211e34646688bff028607146a686ff09621ec42df922b04b620cc80a82bb047e1f2c811880910de169430d85f10bea15fc1f283551a0d20ce2a791fa8f634e1c6a2834904521c940fa8cd9061616dc14b86310f6a1ec43dc8833047200142244bff8a3e423c68c93871a8a0d242b7822902ce31a401c805700de1ddc81182412676096c15d9015245618c48f88cd882df168464b82b1196e0a1c698871d0e5605bc0b386bd18fa3204915825b181e2ffc01c805700de0904650d0230eed2ffe5ff8c6499030b54158872503ea0c2c9044c7d8ade31bc63f8c4d0d564382607cccd17ff0aac946416f8b42325c1588c9702de32dc650416f996e325c1438d310e3a1474290872b0a3e05bc6398c8118fa1af463f86ab17fe4b141af8c0e9943041c392871d0092050c0e286ff0a3a14841558ca114562c3c58986e7273932861558b188b4332dc1438d3118da32ec89485a12456096c65091290ad632d462986ab1947015c2d380090481168628f908f1952328c2db822d0ad64e1c659863306921ed4400886f112632d462986ab1156168432e8ca70c361b7420885f4996f325c1438d310a3e11846678cb318da423c23484671952329c65b856d07ce0d544009023105a4c8465293ab19421634675872503ea48ac1854d01810e0952675d01319420aec9be4ccf992e34c469f8d13190211a42338d01008e15bc1ad88012046119c6a3872503ea0a7467593ab20260c2c15d85bf010e09549be8cce9903325c14392fb1901344e69f8d310ade325c143851f274a4ea48478d1324be33cc96bc04725ad344e28f908f099a34c42b7846119fa344c02383591002408c69884610e4a07d414e8ce72756404c18582bb0b7e021c66582550b1a4df612d823ea1c300e402b90e0a4bf12c49d2851d0a42147c1da8c0117f6349424d8cf9199231841f3925e9a7f325c69f846919f1498e01c805724c5292e525937d1499292e24c84a7149530de23c8c369a7f34c42b792da9a2734fc1f38d12a75305bc63953a588d2325a951c57f00964a8a9c9c51f0a4602241f1537b8a3e148c20290a6993332649bc8c8c81d3084407452fb82de119463952d1845a15a49684d519aa21ba46a652b7827e02f28fdc2730be10a1e1438cb0a0c318cc3314287a3f60a1c69a4cd7804e050a643c0571c490a1e64b8cd7050e34c464383f907ee34a42328cf8990f16d401f856f0a3a147c96c87c10f7a1e1c404887f252e41842ee81a319f21b7428892b6850f0a1c6438cd6a56f00fc2b78d2925f622d42348d3a990f0f949c7872503ea0c2c03c803f26f64adc6438d3b275633929bdc5b5036a4dec8638d2908ce34ea9bdc87b110640ec3e19293062a446a66bc287271e335a999c26d05014b6601f9350a3f70a1c9ba840307ca00fc698856f25b2202c8fd52d9807e34c42b792d8a657041c0a15245862a4caa8bcc467192d316e1d3889c8edb15043314287850e325c2328d310eda45e462d856d194d45e60208ca698b70a1c64b876d22f2316c403886d1a62119c22d8ca5197632cc31f8cb50d560a84331517988ca45e467c51fba0c233e23b6c45b08ce1db2830c35919830e8c692476d807e34c42b7846519821db46834cc1807e34c42b78cc10edb1db48bc4cc1807e34c41148c5b08ca33cc67e8cdd068e01ec07f82a520c21ee43af8cc100ae31628f8c5b70f6945e69ca8d10a25316346504c5b98b632c2886c3a32219316e23384651a6215bc01f82390f8220249c382b12252344c6798c5b069222aa894c56f007e08e43e088090f7208a49c3851f0a460d1c9ca8d0719fa29e431987b505562c441e08b0ca207084c3a4833b210a) (ReplayFast.packedGroup 6 0x514e00a801f017d5146a118470a89f13c4261544d8e6e129c26d8528976f136c2688bb68ee31dc444d483b90761feaa25c7230e361bf420986fea893137481353dd82961a249ee5447a37620a43fd54458aae157430c486b8a3645dc363886aa887079c2484a8b95162a1c1888b0495170c6c1878a8aa64b0c1c9928308a883066c12a53e38e461c6ca204795a7c61e52a20c5eb0a121beaa1fc44d092150f60f78816a8770d7c23a54398092050aa1bc5b90be150d628581cea867170c68046b3a1ee1acaa18c7230e361bf2435c84510d550be2dc85f2998b184c662542d95360c7c5c0542b86422a32a14c59f0151509e9068426a84b0d441a6848ca84708cc1a886510acd237646c88dd0acd50864a389490acd24fe49e893f0acd507e0de80bea83b0ab47754b6fa83a2dec24b8b6ea83b128c24e8b6a9d9b3b341cd8ec08e1317e424946b7889a434a359c6b70e121acaa0dc4cd08d55066226848ca82f088429b44f789ee1322a0ac1592435504e1fc8e0ea393022c12a4c1d97ee12a460e4825a2ee47248dd468f841a052c88b415181a205441b6868f1049504607c8a24a81f0c7c54c540d89f6457aa05c7410a59502604e8a8ea22f445c29354079e620e9c7914503844a140a310c4a30c41501638d87290d79351e6a38ee11ca20a9c75646218b3e1882a01cd5b1c620e9c7054825904a10b2a00c50d0dfd4ffe27f8474a7fb13f429753f9895205349fc53fb82964432610c4dd18414fe61b693f78d0e120a9fac7450a594fce2538a2e9c2b077421647659c2a1d929f8c3a707423ada930cd7f1d760e9c76e406ba4c201aa82cc04720b12f1e5f78621178d2f86398872f0e520b2417f81fe8cff12942538be08b070d8433f8582984700e461153ef86ee18629f6c10f03fd4fae1ce8f74a7d3127c5b74cdb99b61ee27d7cdbd1fda0e847d753e7894a4932953d2a70f794d8e2c99362a7cb079c24953d183ce1c127d6c39f1f593bf69e893ce9cc339841518efca6bb3a5c1518f62814b00fc9ae80a4a09335e41518d9882ef05dc6bb41d5a0920f320bbc2a31b2d05ce0bb81d502e54f8e3f5910c9dab133420f4df79d8637dc1f58ed4a76b1d049da430d833e0c3253bc68914ee444a9d9c0572765371e2c69343001300242d24da98cb6490a3b2cdc71b52367a0c6c18d0ec94f7e10684a70d12052c3a093dea7c313c4225846aa7bf14b442d93dd8f421fac451910d02e20a9c35853db8eee01b29ecc4a716f14f5e344814b21254f563a0820d094e14b29c4c01527114f4e51d8499146d4f4625384a116d54f3e51f8b7b09362dba3ebc77d0fad4f361f4889ca7970fc421553c989424582310c73f0c414f1e2518a30a78b2c642e98b0aa7872ce49e0c5d3168d4efe0838294a77b00cc0a153bb8a12143405e53b9a1ba01b29dbcc6f161d04360868454a76b128c9cfd39f0a5902a634486b4814b02a400180a4a76700ec03690af11394ec687b852ca75f064c184440988124262310c6890c421ad44518888a75321744428620a74b0bcc7b54b35a74a0c741878b34a74b2c9c18b8b46a72b4e5475c83f11bd14e561fb83e91bd94e0604380baa6fb2d8c595831316713e9668281269c9b3e947eb83eb1c994dee0858294a6db0c2c918819b017d4d3e650806ca693085c0e3533f829a46128f6d1ed06b14cde45086b0a64b023c12a4d19807234623f3c63f0fcd4c8601f93368fab0a7c3ea47d9868e1f62522c4a11489487e28c921ea177083485d530b893a4db2980c2ad26154bee2b8933ea513010c9445115894a4452889c20922253e7e19b8f9e9a27043c68948f3840e23ca661c211198531be24c8c6ea59f00fc11c52c580824e52834c33320d14b060209380a56b0cbc96051bb81a246ea8bbc18b22ed460e2859182a27f142489f51fb8af647ea946c03926a1497e0239324a40f13f4298518d89f24632455c3431155225e116889690c308a443050178a3e405a8fdc04706b1316e2b68c5aa26f012c2029136a3e301e42da8246a3a715dc94744bb89760f828b7c34700f64d243af51298d42481a825c4f52095443634482c0a1c313bc8cd50c38a564834216504b889640e60ca84c68ca71ca4391865321f13dbe030838c9ce3017c0ff4d9b9b3639c414e8e549b370aa414f8eb09a8b085c06a81fe9a7f366c69f8d4507423e2a69fcd3f1b39366e7b78d3f1b353dbe6a28f6e9a9b03dc51242418b1a09026a3cd4705460abc7ad4d479d260a947364d45874e0e6c7d64d3f9b760e646d34d19a58601aa689c1f503e633ae8da8296981b082c0b848f389a614a2478c8f111e6159a602c205041e082c4ed4a6d8d4a4b3c60684a714d920be24c8c0489cf0f9c258932109ce213c4174cd9861e0c445564ccf8b92024c28784fb07c1333630080cb0ff61fe43c88829110a45bc0734cc58c1e159a661c0c92442447a459c749116532f60658601085932a6043825699031c6c39186fa98fb1d2c35e4c058e82490a566c51d0a3e300456684df180931be3a0820d23a6492a631c2af054e3292605c4d3181529d62688a7498af347c2588d1098ab03e49804c4b88f249fa621c2b30529303e07c80f719cd2ffe3228454950715bc07c928494f3191c3404a25808640e245dc2a318ad20de9218833906e22823d8c4590d791e6e0138019016d)) (q (ReplayFast.packedGroup 6 0x39a9fbc14d09424fda94fc28101c2185c94f8434a427082490947a58f4a3072988c745249920be3a09311105d534e3a586faa9a31c4431354cf8c0a0cbc28b87f70ff61fd441c92b510ca12cc240407380520f82038c66918f90006039800100e153362cb873297a349dc5e84889893a222294fcfb504d92ffe23a8bff08d9017e02f838c97a32f8c1878bd098431cfc6104e158a360cbc302929f04c52226300873f0b3e189c444888f10723852a65d14301c94a0e02192829c2b20a470a54c99612531e59b831d16a924c609a81ca925f24bc4988030a98b152c2aa85f0a62f2c1498b8b18a98717141ed54c18b7617c2a5fc50d0e0552f639187170c5d324639f8c90a97713fc3c751ab8cfa1c0a7fec67318f904a63a18213223a128c8d541238442493a002c129000a048a0edc1db08553ee67fe83a11f71528e0f781f701292fc61a694ba97ab2f545f8528f806e4a3a980c57126014bee01e92faa87f15eca5149e584122792a0cc699287d2fb639f8beca81b1a64a0c4533844214ca8bac60522e9474e01d91d2a7a700e411d53cf8aea4b3a9b3c6cd28191ade34c86b6a2df00d48b7444186921102815c34d205542c628d90b0a4031cdc9b3444781f2111a1ebd20107ad3bf69e78efd27a552ee2ca85668a531d042944fcd8baa41441aa4f959f2a38f41f58fcca54b00fc9524c07980e305aa5cc5c107b52cae59c8b2b152152de7168fbf07d63e1a93dd27b0ccd52d60f784c6909f213c4024e1f87ce387a25fc091097e0682050c1b1024e004405054b3840a52a2a58c223216544ae3a2912b0c4952a6a548c1ca7531d149d4852aa95f2cdc4598b4ea95b15bc1d08059085d445e1069116965f2cbc5a054ab843a03ba985c20b261552a689a9494a25f44bc5a1534f80ae4d3aa53c57f285d475e994857b008e475aa52c5771de1528e2b9856d1ddd52862b785750af63e82a4fcedf07d23b42a4ec6350cc9526e319866497f304e40be4a6394c62fe2a03d4071b15524e02b842ea0df015c2ba842f807241bc11e40c1885e0302952c079254952362ba823c9e0f016402b8f06a8e751cc59b5401a91a5002906d20d237151ce5478311165151b61058c1ca80351cca364b2b86222caa897d493153532469fa859f18e930862cf86268a4f19f429394309327134c4c9486b92e626dc48b89ab12fe272434484d710d530763a3833a97bf15ec9394bc789262992577d1ab22392ac62bf83b48a4f2bbc13f827b0b720b8c16682e10a4e30742f98a5d8166143c8ae92648a4f30842934a4f841a18863a2912e8a4f16e4391871b0be619ec2bf8ab10dfe17342fd83b5099a149c52f8bf3158e2fbc3a282010cfe3242293c4cd0c4244c45e3820d0a4e1d0442e88850c4a51c45ef462194ba2954527862114b544c625384a917b92bbe57791310166143ca43513184fe2bbc2dc85f30cf61c8c38d9400983b1c8c38d867b0dfe09c413f8c1d01ae153c10b82cd216634040e291c722612cbe5978a98a93316349635497947e12945a9549386222cc2597c311165d51062088474a85343f4a2090e295df2bbc610c50918414cb60f381f701dd3086391871b26fd2bbe170827f05c62ac413d85cd0bf65234a1494930ff2221499694970e9218946108aeea9275234a49532d8ff61fe442f8885265a525e62294958e8e1892a49c33b0e8e2dfaa48c3111459298e2538a62a85316e413d8ab1291a09fc2f9857f0cf60b8c16683b50e461c6c37f84cd0e860cec3fd885f0fee228ca1493c794fe129c9e354298e8614a43a18b21169e50a45bc5131a7da0ae2558c71b2261288e51193fb1561523e1a6834b07595236a39820b040a28825eacbd506260c7c55a4bd597aa0c44576548b822611c29f6d3ed05314fbe14c82b897af486c2884ab997ae0c4c18f8ab897af2bc41888bd6a763088438d87049fa316549f74f8189b614aa7bfc74109324ec44174e4389e61bea270c4e11419306e72183f11fa122b660d8f7f115a0fe41fa8f809a1b34343fd51138952444aa44c05d0485521e09f81cea90b13ac3c7548389fe1bfa277c4ef22bd2e4e06580c9172552063848a64a8ff0c845ea547da62a490aa3dc2a91d252796105820113c94e7e3a0868709324e7a9f2d3e50e090e161c28062a5874b0c0374109821211aa8b5c7230e3645aa5e4c31517914fb6398872f02164fb2a3cc4a70952265a47ec99f139e129447e4bf195862f2c18c8bf097cb134c5f254779eb60a7477054758e461c6c279937e979b191c14a4ac581ae10ca557caaf17562f3418a8ac497db1d043a18bec9f5736dc7d583a11fc151ce1098207041a287a9aed35d1dcd51c66db8f87074e3f82a37d12914c9519e2ca838a983b152ca334a718046007c00a815f00c529a660e8a7094cb29945344709a84a1c22a36ca5b04022b0aa28c64728a151ae2ba8c22a8d351aca34946d09322642a35d46b13a551b62519468a8d7271424b89a0a8d3270424e899a956f041c55b4bc797da2f742cf8bc6a8cf153430c4ab7956e496aa32c4e109b2304a5cfc67919012ade2b18294955f2adc5578311173d2ade18d830f156d25764c1891106362572a31c085010607faa30c04b016d3856343836d1c2a120aa2fc5c304a9517604781fea8b706e405f5459852e0b22a2bc5c1213151561a8834b08d5) (ReplayFast.packedGroup 6 0x4c3cac5490d87724172463c34d06a2123c0f394250e325604abe849511c625dc25389730a6e451c88c84fd09fe25d4463890d12de25e418f92232b16253a7a4c85f0fe6567a757c2e91305246e48d89c7023a39aa754c34d06a23d7c23c8f489cdf0d341a88eaf08f23aa2735c34d06a239bc23c8e6aab4f42dc4c155a5805e00740a1958112c94b167b8834d06a2475c765524983ea1cca3f2c0ff05e60a243f290cca47f203440092c49f2b04e42384f7d83260c1274dc2290aea16cc924823c9c1f0aac1548e9a925f48fc4978f7d07e2383a711cf951c463df41f78e0ea1d343a4a7c8680ab470bac4c1548985ae0a52497c3e9125d4bf601c857525f9388e1f383f51c4524be1fb8e228ecb0d2c1a68765291e00bc012802b003a24ba9e6c5732799254e301860112a655ec4d245938b265222ad0c4cf10492b161a6834f1589567e44687072abd5676064959b84220392accc211244348842955597842244aaabbc34d069e55daacac5090829564e253849b137255f44d95591869a0d4428c851b11de55fc4d9558fab1e274c3a289d6ab1f1cfc3a089ccab0b158c2a8834b06a211b4ac2846aab1b0fa47e0558b84de260aac4c02f069600741a8846d08d619dc0a155878c021882ac2c13f0d0132462518c9093070d2c1a6948f1a7e260aac1c34d076156061a683512aff0564247557d8d2e5092299c74f0a6551563399454aaf7185c1a6834f01c210e2abcc1ef03ce072aabbc60b0861410e0709042aaeb063c09681caaae7174c8955395842a48ca6fbd3951bed55c62be85f29d7328ac2528b088def1bdc37887329c13382425484a3149938265d884a7149137b67048ded00823ae2704c03f008e3822ab7c09107c50f5e27883d6a94316e42dd8732a5af15ec96b47999fca3a2c7df8ed90f323cb225dc6ed0de211d2203c4bb080e11d28c9c1c523254b7e2a692de82bb0574ab0543fa94250fc76185691d8155b638c8490a7b34f6451e533d8ea24cf2ab5c5c7061155a62cb86970725550eaa18e30aacf1c6416452e188164b82051c07b01453ad672b829f1d6955961a6837d0d6e159aab1c56d0b1a47b298ec2f3263a0922ab0c6970921557e10384d30a555576287841eaab719d4a6b540b8422502a7a8c3f71ea23d02a04d40913ed024e04985c904a9040608087ae9ea30fe47a88f5508ca39b2aacc63324f93d461fc8f5108ae3d527a8cd9307f23d547a8846301f23d6c7a9816d1d5a4c861579320aaaf40b4a7f52e582964b949fd51a3840602748d152ab88c6072a94ad2ab08e1446e94a829d20761ee488d517f8ff620a430080cb22fe032c3fd87f90f22221407294dd012e173420d51bd8a4246f2aaad1b5053112ee23a84bb08e1114e0b186a1059106660cc84530989122e2458392aaa7085c0e554d18e7e1fdc3fc88a3110a534435a5551865a052c3d4554f83d607e40be554d899e0ee48eec52b23ba12e2aa5c6cf0d7d42560ca936709f642540e581cd2a27102ca8955498a1e1c0aa2ec2510116517263ac4a50a59261e30189858e8a31d498848ed930e261401848eb91da23ac018417382e647ae10591eaaa8f17bc84855458ade08daaa1cf8b07ee3fb2aa0c5bd07c152962b694a4aa7f0fdc76f5291807e08f4948809eaa7b3f8c7df83f11c5948f691e8b7e8bdf157c2a885eeaa77152c1c85539846209b2a9bd1cf038d54d601e81af014d419e2ba9067279d54ce2c685a493c3082c10789e0a9d3129c3a094e882a318140a855318b6a1772a97c22d00f21d7a984c5792612526aa96c633089149ce2bd83a524e5336e66d8238a10b4c448428c1caa5703243d646758cea19ac2b352398bd618ba0cec19d247154a60ac821502f9213e42784e4aa4f13f4a92c2230a6141d6938804301ee41d2a8ec19f0db20c22a6ad3150d5d0e0e3098383086d513e1a7857d2a39503638d871929a948e60cc803087b3112ca069239091e1c8434e81ef0bf2159c1ec84caa8870f54a2750b3842e42ca927d24f0d2e510a039c0730acd53663a794d8a2e7067c8b946d18da21b542b355238c161f32a90c5790dce0aaca4d551f81ae10da891c577224554762de8566aa3718ac39945b789e60f82040c51b0a2e02042db83ceaa3347942fa55178ea618baa8ac75529ad544e044804901755446205950f811202eaa86c2af27a5541e28d85172a0d448e1ad91232a1718cc28b8519088520f637184e2895b146428a816d095a1114416883caa13020c04487ccaa0f01ec1e4502fa05e111628b851901f21112426c80d1099541620880bcaa071d6429755018eb241920c4d03b00fe09240c4875ea9ff16cc1e654fd806a01b2a7dd023242d47869fa91e1090553e63aa90e6a15b182c8569228a9ef1b942b885d6a9eb038c30d94f386720a023cac0f501e603dc3ca4a77895229da9a5c09326954fc611085309d9b006c01480ba9afb35f49f88ecc9afb360c6bd83991af953c634e8492a9df46d4149527d8af249f2326c64d0c921ccaa76c6430c821ccaa3ec74328fa0ceaa75c12f027a0362577c74915dd53a63fd885f2499539e38886b4a9cb1d1c577c21315dd538e34a86930acd538619d81dd0fee1e8490954df8b7e32a2a6ec6010c49450e1079142a9b71a1c25086b4a9b313fc29754d78d2e1af2a6ac37720c607dc21b5143a286)))) (q (q (q (ReplayFast.packedGroup 6 0x126c2b1855105b223fc4ec8135042a43cc0e38681032611fc4c042d988fa016c484853b05b223844b68135042a0bac0e3898303260c4c4ad42d98a76158c0178371052a0b4c4c1831d05b224021b8ce6f06e20aac2338ea88a7704fc33b90f2896f158c2a886a50942126447c89d5026a08540e390f303261a044bf847f85ba0c4c4c1447d80b614344844425869a0d3c1a88424884713f428084ff0846235424f847ba91e2442212cfc908f23e9a211c47f12250b4633b8f9480b7109402d8423093a128423d82d1035e11f404e84ff096e2404460831f228e1d6c4c144b787ca11fe1a5834f282e551a23ec02f004a00ac00e84fd12be23ac09c90f3056639aa23dc31b2b4d109602d8423093224fa211c7e91271040627989bb030e13341a5834f013a409c08b90f30cfa1be44b282a91bed016e3f4805b0202271427f89c706420c7c4ba896486e339ac1548e6e8203016c0d187e909fa13fc080898306e20c844a481a30ac600bc00e82eb05be0b4c4708143052a127c73581af05a10dc62b1802f003a276417582df05a624044b68143052a246a080c31f06363d3c4d889d9093e1d541689147013a234a02dc7e9069e0d4402d8101137645cc279897d0632271a080c05b069a0d4423d849702020b441b884791bd60aac1548e1d08ce37721b8cdf105560aa471d84671bc10b461a5835105a211e46f891d71c190b461a5834d1c0e475c6f54101892e0d2c1a6834f06a206bc08082d106e2475c1e4cf7b08f23db21b8c34d069e0d4476384791da50b461a7835105a211e47698e850556119c7e542d1869a0d3c7638e7f0556119c7d44101835e125c2b1802f06960d341a78351020211e416884671cd6393c25b8e7485a311e41a5834d06a211c41688eb71eee0aac1abc03f2ab10b4603d81a30ac600bc00e834d00820fac1ab8801100e203443683cd0a7615141b88ea91d9e4b6c14d831b02860a54168898286e341fc190865c8203125c1a5834d06a21a4423381011f663b2c7b882ab23ad040603d81af0352125c103851906a211f423f81010e760c841b8804107d6475c1ab8ee3100241fc40693a686e301ec1a583511d7a33ec7c9803f0dbe215493e87b90a8a203421183ce82030d2c1a881011d7a3e4c155803f0af249ec42a410180f614641a0835100820fac1ab8801100e203443683cd079214ec2a2854706e2109432e875f1a860402348c1af0ac600bc1a5834f06a239ac73c8e53096f475c14d831b052a0a5c4c1917305a6272a23dc34f06a227248b984f312fe0c644ea405b80b624fa219c8f9093e523c4cd405b8fd224e43f4818700b612dc24d869108660d2c1a8831b1e9e19cc23887af2af6237c09c894c8867126c1a5835108f60c6c7a7867308e21ebc21980d7118204e44624433869a0d3c21947af91de04e44b0447b893603247a784970652081c0c38517099a0d2c1a885090ce611c408b831b08f61ebc3b787ab10ae06dc88f809d135a55dc4d2447b86960d341a8847b08fe4b12348c749040e13344dc8ac52af623444ac831f13b214244d7809d234112de103958b130612dc24d849723ba23fc4ac89b9158a0cbc8dd80c905a2487c4bb458fa91e23a225bc9830ac615442af8559138a0bac47884a5291e26421bac09d1985016e0c385170fd213342b185510abe15644bc85091d56081c7af958b1306567c4e289c712aa0bac361873b24aa0cbc30280d111e2215c43190c3094a210c3b788652aa212dc02d858f0c6e1a444078374ab3f0d2c1a6849b092e47741d59468a3bb0d2c1a682eb075623a28ddc8d105d623027afcf5f20bb0c7c4e34f5f89363d3e18f831b13b224047a4c2e512d93aae4e989c113aa0c7c1a5834d13060bac47c849f0756266a4bcc4af03461fa42668511108a24fe2b185510abe156449f4845830e0d2c1a8820712f23aac42289af0ce60bac238898302720c6c4af4845840e061c7a489831e9e0bac42289c49e930ee410381870e9214ac42b88431ebe20847a44f5f83460d2c1a889c50ce611c409c831b2b493d3eac5898305d625627a4c4b9096a1c3c23c84269d57158c01780250aa200ac2af8559003a23c447583b9108a237cac587490a56477442b870f1042210c2138479096921161dc832f2376181406888232162211423d84b492f3126c49c497585be260a3f4c4cd069a0d3c1a89425091e55f4ac086830e421ca40a281ef03ee132c21c88c705821fb43f488ff139626e44ba89190402061c95a89592b160c7c4ec850909fe26bc4e983b91e9125d6abe834d06a2123c1a7942503de1c8426589cb2b0223fc3418145118e0b043f6885f03ce1c644a7870513a5253e106850d24aa27623f4c34d06a21254ac09425091e079c0fb834f0e5210e40f787210996158c0178025005600744bc84a711ea23bc3f488d50a16071c91b88eb08ce0a544ba88e08fd35604253834d06a2123c0fb834f284a1ca421c88ef03de1c8426588f50d06051446382c10fd21fd43f68207030e4ad44a788de92f325bca128683069a0d4424a9581091e079c0a288c705821fa43fa87ed03ee0d3c394843903de1c8426588f9139226dc4bc89170402061c4a792b512ad25e62b1802f069e142c0e392371356119c14a896b12eb0ee47a782ab1d5525ce27e8501122525bea128719069a0d449e8848e929f) (ReplayFast.packedGroup 6 0x123c0f38025284a1c6429a893e819f0094067812305a6074ca7c891705a20d044b5832113a90b4e29282d905a6125c091847b019e0f24175898306360d047a480ce86830094a2a42d38246033c012834b06a22454235846d027225940e986730642271a0e9c0cf05b20d44012834b08da04e423585630aa243a2091c0cf004a0d2c1a8813508d9033e0128123019e27040e98507225a56120e9c025005e0d2c00e835108d611b4080c2b70285033e01280cf2b120404250849f291e2682080c10111fd033e01281d3019e141cac241d3804a44b4219412383a6523c09141d38ac615442af8559092e129447841239322126c4744025824624e4a4781d3004a126c24b88e8804b074ca478025024624e447c849f1335074e0128123291e0bb4a3440cf91f212844e9402b936e564c4774025804a033c934802b003a13f41b840cf824624e41a680cf07ca0d0427f85ef05a612744eb89d90ba60db40e983971f750b4ea4784ff13460b4c18f95a686e3140405c40cf819e0d0628084fd004a00ac00e93650171033e06784fd135d033e0918939093a13f40674123869a0d4424781e7284a1c641a58705075a11f4ac0957d068223a2066c63f0fc900961a595830049016e39e9142804b016c09180cd07ca15442af80250bed0b461a5835105a100961b880251336016c24f88f908ee51a409180cd06960d4437c850d08e20bac48b813913060c6c4b5437180b6048c06683e5004a11dc1a583510936125ca47946911d20dc421286f908e20bac09c895c884b24441e489a286e315442af850d0bed048e091802500b60d2c1a68371075611dc4cd9469093e23e4284850b13aa245c1e4c31f2b450dc602d8497004a0d2c1a683ab0a12142c4d1891108ee0c7cacf89828247009402d89ab092e033ea47898a804b523c01240cd86960d341a880cd06e20f241f8847f1c1903361a6835106da10941f58e3908f2386a012c05b004a0334067849d09fa048c4d740cf89fa262a066c05b019e033223fc4791c0d0f261a5834d069e0d441e4437187ee0fa41b8436d86960d341a88f9108f23dd20e9c34b069a0e8c9f540cfa82e0092066c4ff07ca0332012c34d069e033cabb9269291e140427e84eb004a074c24f88d511ea23bc460836d0772027470c41d3819e523c27e802509d649a4abb899505a6263446483b9013a0dc2067c1d3019e1d54a47850109fe13f427585ef004a11fc24f89951346267416985d3084a0ee44c6957b228e254491188c888ff23ec46a890111ea174c21283b911de55ec8a388df24462302012c02f004a00ac00e898b093e23aa1b8c34d069e0d4470c84791c41074e2508101893a163a067c34b069a23fc24f83ab134103361a5834f2a8d016e080957d2b02016c0678973005e0094015801d03a6033447541d383a60dc428588d486e3129c285891683a7142c48c40cfab0255f406781d308fa163ca4783419336129c4d042798c024ea20e9d581005e0094015801d03a613f447541d3918e13f4100834d284a1ca41a78351091e07dc21c81ef0e42132c19681e70e3255f44d789a9134a26c428b81870e6e1b0c29b9147135a232c4a980cb27ad033e27f9581005e0094015801d019e142447540cfaafa1424066c9ab094e26ba02dc34d02025094394834f06a2123c0fb843903de1c8426588c7065a0514ac0957d092a016c26683410696033c13c958f03a611fc100837113a6272c4dc955f0772215c6f6884301990dc60d183e5069e0d442658283094e26dc4e68601061221aa13cc96f0201033e1a68101284a0d4424781e70e321c1402d810106e20d34a128729069e0d4424781f7087207bc39084cb118e0cb40a295812afa13341a0834b08fe080406789d3139626e41dc8ded019a211c421882710ae46e429589590e92562a067c14506960d3c25389c9136e0ee46f681870a2e08041968341019a211c42588270f5246e4065895704f2233a066c187045e223425a870f01fe49fc8588835019a033c009447f845e0d041a5834f11f223fc47a88ef2b221d0410381870772557c6f6885710861dbc25a80cd019e03fc3b3927e86e30dc40e9c34d284a1ca41a78351091e07dc21c81ef0e42132c463832d0d065604abe84cd08fe23e446a88ff11ea23bcac887410a1a0ee448086c303a61fec434860511be420cac5447f869a0d4424781ef284a1c84463828308fe129c48b84b712d60a14184897e896f079c0f7923688ff0d34a128729069e0d4424781f7087207bc39084cb2afa13344e98919139626e44a78857108645dc184898088fb55f423e84a50952274a23ed5812afa23e425188fe86e30d341a8848f03ce14da169c501122104060808371138d040623e89830202271416989150ac615442af855908fe0b7447884a7216e270223fc32112c911f6169891520ba0dc608084ff05b3523ca34410185a62454266834d069e1a941748983063e271c27f84f30a1227044dd89a7108a1d244d98101119a0c6c06b89650a4e10e2169c05b050600ac2af850d0a02271c16c853b12ca0c74ac5898305a625c4142897d0326095418242d99382158c2a8855f0ab211f202dc5630aa2157c2ac87e900b60b6448a850113820dc423ec9c5094e23c4211c215026a43440e343718a1a271c29d8965063a3aba16cc05b0846242423e84b7127e)) (q (ReplayFast.packedGroup 6 0x110622092ea9213037c01849018a121c0a228d19508a123fe10a81ef038e23ee05580b10dd51a0e27a81950d0523e6225921b09e650f247ac21121b51566044804b080a02ec2bf85bd0ab120464088372889303e422448f1859a0b549de48ef970a2e845d28b9702a22e9a475c08528b5102692e840922e5009626a8601004923a605680ee8b57136cab945a9841201a48448c208a7316ac29c85a891cb00dc98f48e38b2a533200ec01d2ab519d600e867480e7007403946d1803a1b421ecc01d07b1067600e819c91c30074a9b48df803a53aa46ec01d239d236600e94e291ab007453848d3803a3312329c01d0ca5234600e926c919f007492d48cd803a41c2465c01d2439232600e920a918f00747b94451803a1142462c01d220922c600e90f88e73007484e415f803a057a375c01d203117e600e85f8806300740184567803a159a361c4d50c02174c39c86c3004a22c437548c394962c5a460c8c1133e265c24c898e918323042518497138523064e7849d137922fe2859144912f07cc924488d8d4a4f1a3ecc54f0fb121ae39c91d490d3083c19d486789aa2432425c6cd1c852116109908490671d549fe448b8b2e122a27bc6cd09ed20be2bd94a48fe7084c4f040718d2601c206cc01d04b6038406c40a1807a02823ecc55728a11d9610692008b1f08cc55b455f845a1f6217cc32d243d062e06f91de81531d0c054401b8abe062c00d8a5d05f1156e93280b322b9154e7a38f511c010be62b085530b1e186c2f982330462006c87e89270316038c2af80e1065e141c49e85150e8a156c17c82f31df63d64756825d0aea364c02b8d19190e083485d8c75126e218c22995511249156e11982311e423a9c14e89210ac2154c2c7861b0be63ccc2ba8ef70abe006c283893d01c2180c0c580e30aca156c6c580571a32321c1068c9105c650822c7c18b04fe250a06bc0d70f99062e3f988c30eca0c3c2c785170316083c07080c9065e08cc49082e105c623644a3874306761fec0f1814b029a249422989368b1f1fcc3b2830f0036163c3a6855f127643fc33e89208ecb1d9449547f3846608c400d90fd124d1d9613e858f846608c400d90fd124e157c00d876504321d4484a80e1065e15942a985610ab60ba417382cf1186250c49d942111ba249406486030a2e163a3f6c6971ff91fa625393d50dbf14ec42d46c785b60a022afc2330462006c87e855f046608c400d90fd0dbe0b6c363890e8fcb19f417746df8fca1b7c188892a8dbf08cc118801b21fa1b7c3f2c01b046608c487e82db0abd1f4614e8e5a8f5b1b3435f476581c2096c14046df8dbe25ea3a4c469082d1b7e1198231003643f4363401b8036252c495823304621b7c18f83050326241236fc76512551a0e10a89308c7314dc28845ef80824a5a17bc63f25421f9a016c4a7222d006e16d892105ce0b6c17485530aca1a04119802d0462006c6a381431efa0bda2c8c2192395157e4908927062a241217bc92112960c5c49342f58e8a180489291da81c32474070827111850386070891d04de24aa070c91d01c2032c17a40e181c224d217ac91d0bde1a0c3f28601061e1d2419482110a2a08cc11888bf12421b7c77b8f211d4e0bd417b87d103c61eb484990b1111e00fc2c886391d36157a3e8c2bd059a249236fc683061e24742f787e512420c4c4a583390dbe180407082330052158411882f31df63ab43e888971e9610ac1f1882b0f2651d47cf84f923b609b404b900c8fa31f4481d90290f724d8c11b856f20811f9613989428d07247434189268bdf17bc49e47af8e9a48e23b3c60129511d96189892686a3083c3a383508dbf1a0c49586c7920a0c444934691841e30722f7c91d0bde08c4348871b04da07a490346a78b3e5342348d3fd0bdd1a0e1198231060a0c1c0f887232a7117be48e893304e617ba302c601296517be13885610aa617cc766915729b2250c2f78e331186027448245ef8ba6252a070c0e10c2e54e22c7c6c70316082439f93d68ac704d4a94455f8c0252522acc27f0be51546308826c8a8f00748ae80b1239d14ee344814b0f421fac451817127f61ac425bc1171c2112d6339872118f91256184830508ff171c680402f83263df4185864f005d11f600e8753220111eea6d883327ed10fe29f86a68867302456784d9180110962c6856f0b4d0f2634a8598872f2ec44598ba086e3264c4cb436f921625a4269896686db1d1c6354351999a307200ec01d0ec90d3e39186fe869b0954185434b8d121ac21a0c7210dfd0b667268e291f060fc470b42d38e7e167c53b42d186de10fc84f42858e1e10aa0edc213105d074e3a7913282471d0447941018ad64ba444540cf841a5132017c2cf052900ae10890be804b20a43f983b903b6456200ec02f069600741a88025019e5604235846d02020d44012834b019e11b4abe813f2b0a033c1a68351092a158c0178295244e048c1a68351019e123c0f38025284a1c6429a95810e520d3c0fb843900561c8426181450d0655f424a81d311fe25dc4e58b17130208340c5828505821fb495a8959061e562a0e9c123069a0d44067848f03ce0094a1287190a6a5604394834f03ee10e4015851b0e42130c0a28683092a129c3a088e311ea2384472832d0d8e0a1488687eb10ce1814187958b11bd048e1a68351019e) (ReplayFast.packedGroup 6 0x337a02ecc0f03f607d408b8115008615bc114851d0a3e257c69e8d0b047628941a4805d0f720dc43af80750061048611f8117199224cc26685210a3e148c121894b08da2ffc9c380f100420e340908cff0d5a1f6a090c0430ade08bc1f2835523ae200440582a312be1d84811879f19be1ab4090805d0b264d8c4459073034e06b406882f8848708fc08b856f045e0f94266846d0e4a4e1c12183a312bd08fe0508c9708d2144c11f472599fe0ea462c423f8142325c23482b7045e1334392871d196e08fc352894d0e024b7c4ae494d9daa08ba11fcc9708d208fc664494b845e0f942128877101247ec0b784cd022e1ffc23682a3129d08fe698816f045e0f942b7842510ee21cc404887f23f608fc6818cb705521ffa11fc22f07ca1ba43b19531047d24ce8cb822e917315bc02b89328fb7329c9448cdc88f311e483944338a3a147c2198acd09a61344569479596222c4c2688b188f1353fc008952c8abf15e4152949c847f33cc9c78cd281f718cc31a896f1965028611783e51a62254c65880fb0086028469d855f047e1b9c14385210a3e33bc9bc8d408abf010c157823d0f7e21b431a92bf11723522050ccb101f6045c6988cc90142254c0b7822f07ca1334208840b08e64e1c4a682431a0e157c67940fb9a62332465880a112a603ea289ccc119f103ee11783e50a26104407d82ab048633e22afc72503ea3374184863529be334c179855e81f734c411783e51a0e090c660829d01f633c2289c4cd12d608bc1f28d3b1a6a0a1e15582370f7e1ef4436887f0cca15148634243a0b245ec99440a19a62254c3ed8cb11a7634c4117835f07ca07ec38e851d0a421cac05086bd18fe299435590770f122b441d48c4c814334c40b7822f07ca133428e852103da07d42898287036200fc08b82af0392289411e800d01ee03d43dc87c10f7e408c3ce878710da0904121800501420cbc064820905f21e54571936f0ccd1f6e6988953099a1f6c4a58d0718e60a1c0d88117055e11cc512938712b5252e3ed8d3112a608bc1f284cd0a42147c82c880b0f864ca41558c85050e045c9b8894a8fb7133465d8ca718da0a1c08b87db08e625be9c38ca492d71b9c6a84969a65215ec8bd905892bb4e4c20a47ff80864b1a1ddcce708f2337a117c51d045e2d7428f822f0ffe0eec4b4895d12d609f44ac496b86362a424b4c7ff12d213344ba495997ca2af23ffc96f045e1474290851f0ffe49044ac8c11093625c24acc72b1ff91ffe4ac896b045e1334392871d03da07d428f85230e021bfc0e5937308c21ffc60b89799a2a12c469e496b877609f426681ed03ea4ddc117896f0a4214745368b5916722c2c51982130e8225ac1568f7e92ef283c2688a0a92eb1c9438e937e92e719b42b3496f92de07ec83b496f92de08bc269851f16b50eee117851f0776426c28e8b5c877725bc28e822f16ba0eec4b9822f0a3a147c4ba8c14877725cc1dd8117045e147c3a28975182225b44b84975845e1334392851d0a4234943ff924092e704d41dd497194ea29ba4b7c22f152125b624d896b829a4e6a4b4c22f0a3a147c4b38c1f1826136456c496792ca2b742688ad692b3147c117895892cb134c26f8c1892c324d45dd495f99d20a8c65a495d845e147428f8aa892b32d6c2688b62929b252c64f8c89054a32324a5cc6319e20a8c65d49498aba153c2f943bb845e13340f681f50396325c0d98a90845f252468883e719f225344a48d1107de252c0fd851d0a421cac291857f045e31ec6848d250bea17cc7fe85550726514c83b8efc845f25344a48d1107de0d1c698816f0e3a1cac28f852318f64a8c1ca8d2512ba34ec35e856b0d56256468f845f270e325c672822f0c6a4afc44987b507760ef461749598a42147c4ac495d999232dc22e8d1f096203e423c92c920e525662588c3692ab1df44724949a6ea25224a5c94b0a46147c4aa83db1a21255e02b8cc89297255c1f383ef0a46147c4aa83db1296256467c495b81ee33724acd2a318f5255e30d8cb11a6205bc1ca856f0b4a21e43e1928d18c125564a6895707de31ec1f38cf9009615542ae8561118a148428f827f192602ec22a801f1a3e430468489551a49255e4a685bd1a2122f600a88bc92ab1474290851f096211e461c84db1869254e2b5856f19752546319863519fa253e9c38cdc929b25244a5cd3507da34424a4c51f0a46429c69a83f918f5251e26d88b289db13b489949438e76461a49fd369143a0c4c50f493d8c5a546a2f4c5e30bd2159a49dc5e50bda236249cc6350ae21b942da8665112640ec3f1931c926f036c06f88ca8ed315dc1f986e30ed20d720cfc19f0db24dac184809303a245ca49acbb7177213545df47818f024a5a499d28d00721ee43e087bb20461df448cc87126760aec48c4931a9ae1c5c82549278eaa4532492c2e9050123d606488f49243118c1da48818ba652a23f0c1e90e09177610880c90e8a1454301882b10421f843c98857110e432c13180e701ca4c4429592790c4e015c01a83f90b6a15a41d485dd10f6220481d90230efa1e1c949933b00de4a5c0c2955086eb13741ba491daa6240b4959491b8896123a48cc5a725ba01ba48bc75b22992456375817c9227018473849118ea24dfa487d08f07c21714380490da4a2218a485c2190ea2065480b84fb237d))) (q (q (ReplayFast.packedGroup 6 0x8344ef439b8a1210721ccc3991cfa35dc1cd8e8087331a7c1d383991ad51a7e6b483a11ce91a6e34f869b0acd26a636889a7833a132238ac04b0e29184612d80e10c2a18444d2c675280917162e281fe93471ae435d81fe9343360477383a71d7d267e2df8566933b0d7c2fa499b804e05924cbc3bb20292656020896e824f2a0409349938bee1b242b349918dfe1c842cc8738931f193431885f6931b021c24a82509317021405b4983810a507a4c0c74b0df925fe0f8897d83d2072a4bdc1c3037a07ea4bcc5410b49102604385c91f6a10241f149758dd618fa4b9c6f3090125c60258411017525be2b691ec92d70abc984496780ae163497b495f8a3e02ea4aec1070061256e07680eb03f5255e0f881f70229093e147824f0061161e2c3927092a7382458b44c38da2130a4a8c10b02c9253e37486e71fe125362fc848e814700fc05140a181422c5a0eac5b303a9252e76c8fe5054a3d4a49ec3bb052924ce2e283e2819b3f647a98f2d019a3efa40ccedf0dd23b6a3dbd03522924de23c4c5710b660d1c25886330f6e152440c88310f11028605084a3093a2ef2489cb6f16a62d3424c8b4e921b066c0cb803091e302441f048e38a6214bc0f3926a917711eca2948a5894a2bba44cc8cf01dd222e19a815703f51ffe48693d48fb7112ca2144f1889613c492e457b8af641623e9c8c70f8b0364136479f83e24294807860f086d1de62b5901e82b7495c0ad84548e671b3c37f472f811e07ea395c219221d1c965a88b490ba62d5238ec2af23ad0f7e1ef83dd0b8a131a37bc575046d008e01189128d5b008c47846a98046238a345c0231279198e01194ee8c9b008ca50463f80464e52318c0230ded164e011945c8a47008caaa4521804633aa28fc02328c51476011864c8903008ca76447b8046351221ec02320d10eee01191b486e3008c81542f9804648ca17bc023236d0a2601188a484af008c840423f80461f12019c0230065040e011810283ff008c39941fb804607fa086c0230c9a04320fac3f9014d07b621a91e8835b008c489838e834b2ba44b3416f81ea0694093416b8ada0d6a07fc43d0d16120207dc1af252102865d88499175d008e69280a118a607d407d865501fe008c8eb8c588047314c0fa80231a521194628804302d503fe0118d2903f61c7428e852103da1cac1ca80ff18b211940be86bd14c903fe1a982f681f7008c6948c6908c6316417b837118a5028605083bb035a03ec07f851d0a423bf207fc1fb03da2fe207dc1f5004634a40fd851d0a4207b458b8a4b02ce05f4233846504ae32ea050c1ad03ea028417c8b168143028409c80a10562045c07d83bb03ea008c694851d08ca04fc0b7823f194a329c07f803b23a641fc2bb8801100e1aac35487e3105a21b41448c4b24fe491423d8499144105be1dd81f5007205ae698816f0d564b1a050c16b01f607d405080390af208f43df886d05f2198a050c1f5191200dc0b680a10f3a22649588d3082d70eec0118d2908b64e1c22b851f0a4605ac652452383ea15e493191d702da323a28fc0231a52116c22b83bb0a3e148c0b5cc89194e05b40b545238a3e008c694845b0a4605b46454523991615e40fa80f72509147e9c38cbe81f70eec0fa80231a52148428f853d0c6203ec31a86330a46164c0b692631996115422b80f10fa625422c9c5210a3e3262291c0231a52116c1588ce6847f008c6948cb308b632220d6c3bb0e3a1cac35e81ad02da08fa289c039258d08fe0118d2908b234c40fa823f08c6329c65981ad0ada444223cc499162d10ce207903087770ea4698437183ea475a11fc1f51a62332411f93d282d715dc0b54355947a4f7c59142f98d5634c212bcd0718d2095c66842f785ee34c212bc03904ae30ea17bc3a30e49095e857822e84870fdc5ef423fa0da08ba0fac1f5004634a411f8c530552119c628423f83ea008c694823f08ce32d41548c96847f34c41d481f512ae008c694846708c6325c472877f101622ac1548ca683eb07d465d82a91a96327c0118d2908ca341c63483a525ad08be01c930483eb0aac65841db804e095a0d6c02322f234a20d3c24d061505ae153910a824b0e9c8eb41218ef20492050ccb325de322202ec2f305ed008e6588d31004634941d48c6080470284090823f12661474290851f004601746008bfb0936349202ec16708ba045c11784cd0a3a14840f681f51a4a299433984330392101462b4023814224cc11f81210046191c159845d022e19540fd851d0a4207b4291816b00ba0e349c2817d004225e4a448a6482d71474290851f18022fec53382ed05ce300c0ed8bda80bb0284090845d1a3e0d240508933047e04840118647045e0d94119872f0e5616642b385ad0086045c2b7816f0452017421e87b526bd0176266851d0a4207b40fa8bfd09a6072c565402388ba010c08b8cc90a3a148428f8c0f00464a246748ce700ba0eec66f8bfb17fa41cc2699397102501760fd81ed0a3e4e140be8ce10962299a011c45d045e0d941b3816f0caa008c9c2805d0d5a05b445d87fe80bb05bc28e85210a3e257c63289790ffe05ac6008f7f17f5008e60780430ade33240b782290e5e1cac2cc81a712be34f4674805d047628941a4863f00461ee40d187b5086616b44b941a782de1ab421287ff10de0a8c3b08ce708f2) (ReplayFast.packedGroup 6 0x198608582988a7b199c29e866093a705044e94d0781d6040a681c08719ff099ca2f4cfd88c240f2678c46907693116301862093c3042c14b467f8cfe27823dbc7b701264daa5fac93d03a2041c2374be3983a0cec5f68c44979f33c45e7831917e92b4e5698be306422aea67dc0f701f23d7267ccf7f167933a673d8ebf05463d0a666cf611d2a0a8c7724c8f8aba323a5f5cbf722062f62569c31d06362b4a5e8c0dd0dfd2ed693b8bd117692fa6155947a8a8715bc2c685429487290c6748ccc8aa303642a84b9197d22e445f58825179d33762bc90049547180c3008aa280e71714039837919b933ce15887d899e32ae45634cef8de61bb44e04ceb856611d2674c3f51c3d12f623a84bd08e1339e0ce84ca97971cb438f86bc8217042c5e54ce597ce17d24d5c9ab0e7132fe65f8674969b2d3467293e9147d339624e84a9146d33862be864d0dda17c266fc56f235e08e266ec5c507b533665d88aef1741334e5e6864715bb043c0858add052512f625e845499a33aeca9f8dee8b8b17042e24ccd9c160fbc7bc4ccb85420aac7564cc9884a15bc8d64cc580e2231c6294cc1820e522a65fc5c70b86268a65dc6f9138d32de2fa874b17ce1af25a6cb4d146212845a945df8bbe024a65ac501290d30266048b3699671d2c37f49c1866a2702658ce2f035e3a32653ce3d035e3a52652c5270c61328639f91a28bbf48b42ef4c9f8e421c5c35e4259a696547412c4c9996c228cc59c87ff16b9325e74581af1c59314e3a58c52949f180c5274c8f8a9e17c2646d44f082d322e469843697cf15f4379864d0be52b6e6128be7063e2b6a644d3d916fd3216154829d1ce531fe5898b0f093628aa127c231049d03ee15480fa92730a8449c4c7b841608b2470c01b11c1300e2de8c02939707e44e5416f807a05ba63ac5752a61259626e896486971d0c1a548ff803623fa3ecc55d0fb12e763698b9c98e7081c81f47db8daa1f6a621c64718851cce3a8873289db1d3c27645e9803617a2245c061091531b62f385e118d7006c2b348e791ce5202203c5bd080d0cb619692e4845b180ca544189845a062261dcc3b16892dc65b88b3c983742a47f14a599cba0a8c77c4a5792d23e1a528c2ab05423aca264c4cb08ae1322521cfc11c5e0fac7c448fd98363ffa47bca5914a2296c52195a114ad239e47e947911ee128c4734bcb821e07ea5cec28d060d2b7e00d88ce954b2a9456f8ba9062a2f2a56fccd906362e72552cac319b22ad252acaa522ea2b7a4ecc5f9092119fe33f89d914a931a65538ba1063e2ed2632c73b23a123162f3874d118a1ce48de4c3f987e2cda4d6c9ad03fd30de58c8c37160d2cd659a9316982f305c5174c63980250ac5a34c6194622d4c58e8b4f27be2c2262cc8d91ff9305660a8b40873335f4154839898af2d3c5778b3698a723644e786ed03fd31463728dbe989b02ac058803098972c4c58b93b7145530ce5a384db1671303e6078a2e93932ce45b1831f152118260ca89c8892f182424b8c33147530fe547831b161130ee54e831f170530e6188930c944301c43398ffd0e421a544628a20986f0c7c5434c3595de2dea619c497093e2daa617c7230e01306652084db1465305e520831314593056a078b7c96e32a5418f8b709827524450d4c11887a51ca607ca41063e286a4e4c1f3112e064c4e44c0996aa0c7c5474c038afe100c2fb83690d9a005caa04c01863a0c6c54f44978c12125c2528a36973f52f437e49838096103c4c1460994622d3c24d8b4c8c0f18bc30386090ce91ebe9f187ae94ff1a6c2cc488d911a525c53f48cba54e08f2338cb9f0ce111e65898479161d19c68b588b081ab034c06a88ca88fb4d64338847c97ff2c845b5815116c92fee59b9103169d2b461d98ad102f92fe62019318933718244cd4bef8ad6259a5f2d4d708ba55825edc22301dd26a61be837f13512f4e0ce84c4978f07bc04a815e8a8f006c2a381ca977b475c6564bb7a65a05f20cbc30b032e24f41834ba7866a057c01881fb021e0b225d2c50d039d2e5e0688e14919302cc10b90a1265a4574077847b11912dbe33a86bc96b70ecca374ae9a15a48a400f839295c7159c4d5c69d13552b7619981fa80d700e40354ad78e3e1cc43174ad180c205641c940098b1a002499d4acf8ade524a566c71926ad2b2e2aa8392958b3b2476c839f1afd2af64308e90956f0d7c9204a8186fe00c253bc4a7274129d62b986e31f9929c676c816d1ca129be2e381fe94db3b7c6f783f11da1299e28690f494bf37247fd8ee9295a3eda513c93f144d297603188dc94431d3437e448189020eec15c4a1d8bc2179c39c89c0941730fc6198bd3104a2e524f0ca5b22622fba4ecc4a314bd275e0fb87cc8db716ec36d49d58d360b222e5c5cb0acd1ad639f86b491d7012447548c981a623224d7c33303fe095c4d749d3826200c24e7c8d90d790e463a6839103fd273639681f9178e34824e5c10b12790c3636c830c9393193436d49c78afa4b7c2f849c58a3e02fa4d2c5ed0bca1a6a4cdc60713491a6600f899a87231aa41c8869911890f4e1e987cc9387008c1c849c18d3607fa4dec75b217906b62a581ac93770c9ca1c49b989be4e724dbcdef23ae382a4d9c115006126c62dd89af8da6159a4d6d1bd0d3a159a4d5c37d0b311a7e650806e883b)) (q (ReplayFast.packedGroup 6 0x435c3cc90ed165e129c6098a2e83b7076c0ff49db8572471c14c8c93174912f67578280833712f417384bd03360a041da857f009a50bc9a9812b0f8912f60cd92e30bea006c25e8751076a15fc2328e1a897b2e640cd82ef0bea0a041da857f009a119468c932b068248520cdc19b22ce0b9c1da857f1a320a02239c5bf04a6472469d9428833717d40cd94bb0bb217d40cd875117324b8c2e6801b076a15fc39c86ff099a09bc58b8a070e8211cc295885d162a2bcc442927888e708344ed410f852a0a4c08790d68337066c2bf92e30bea006c73a85d9173509ae5458b06833717d49ff8b9b17320bbc2fa93ff1a8e0b1c1628335129217d4113819b0b7e09ac3188473206a1b3c17f915503f509ae19a826917c22782134c26b2391066e23a8d47058e0cd405e89490bea18c40cd89e104d20a020cdcd47058e006c86b828f03e2066c0278031174e0dfc25e4bbb91e2352caa04b998bea2e645dd804919264e040e2834f25c6006c1da857f0e721bfc3a887c505012eee5cc85f5177608646948971032214340e54bbb85022e645dd85f5244e537c6498ebd0afe012ca1787c49d7b17d4694c50d08e92eee5cc8c93129217d414a8297066a471c915935304ca15fc162897b08e92e8e65c93bf02ae18fa5cdcb9b162d2e665d185f50ea20cc45cc83410c9a2ac42f94ba3850217d4286900d1a512e6e5158b130ffe2c1a5ccc50d0be92976806901114ba07325c2cbbb17460c4c5cd422d845a2e145cc8ba89ab31c646ac43579db63fac71783571fb53ade86b82989d67441c29e4ae7899e2b9a4d8c9b10615395608582909c1f383ca0e8e54891b3f442464c1fa8ca307a1bec37d091939ae7358e8a9d5f42ac1364eab93b2528c2484e6b9fb203e47354e2182da38846dd4e6b9db238b47358fe09d533a2c74986ab1d1d2ad655a829883fb07f439887cc9d3736e47f38e8587523f7a04ac19101293a061498e7f866a0b1c3264aab9552133c26e8aaa9cf725fc05c4e79833a144241bcfeb0d563f9a241c4a10d0e053441b848291c739e422b88e29cf31234247871927a139d63a78739290539ce7dc8dca9c0f0bbc81e8a64905f381c4178ec50ad63b02539c0db086d132e1998290833b06742654a5794ae3b62534ca690946129453943d38062036c1e9464b8b2e192a5c5cb8b1db139c673e82a31e8939be95682369cd715bc17d4e5b83663a5a084c46b02121152620ce771d1e0e9c6b74ba791aa2e9a4b7c1bf12dd307e60f84d71881394e148864f0615393e0d981b51bbd0426084847492fb33d496b8cac8f3f10dc3cf897c99430aa414e8e6c97731c3c8954b898432238218bc317062a51fa3f4c20d0fd126ae4d589ac940f2c5c5c48aad17862ee46508a069c9b1d043584e4389fa11d25d5c755139d056e2ab937902b5197e355865e97430a6c5da4b99988a2eaa553cb9917420c445534d1b9a364cea71dd2df13aa0bba71cc1f103d2071a714c08d269938863558dbe9c3f51c470f83a30752367270fcf8b074a36ea181c2c5058e0c0c44b81fa9c3b0cc41998b34853f0a7c7284bd98dce4c22484c8b31722129c47b40db81b624225c5d2d71f0d2ace1878ab295933fbc7c783a71b7d2abe2ec8cb919950356996821d01de03540be434f8e360d3a552cbd906362b22116caef178608b45c44aa1955e2a9457786210c062e145c5831515410d0638c83408383356424841bb838206ec0fd4bb38d565262551caa329512e1e5248b87176631ec5d04e1b8e721bfa70cd209202a38563279230860707ec18189e09c23057c1644e0d8526351a704d4d128d9381e41785790ade3e8a4d5c723135520ee41d93f68c47188c60e4bc5926a2f125cec1950989199e00d8b9d060a231c33347d385161f4a6fac10b1279272e80a829502a605f225fd3bf139605f2088c111097d37c6197952a8c4744d43114ded852651143314deb8d5637d255ad44509010c5e57683171569378623881d11a8d332e665947694a32944776829d1ed1356639087290e5a26b256ed32f19e923c62de88f08f932b7414a46d18d52159a2eccbe91dc20ab4728452396d22cec1898b2c86b30d642ec43018f92368c1fc8d5883b7171c18081db0a45132e36884ca973f1d345cf4ddd95f245d459d4d4580ae16346a24bf78e721bf2397c0a91511022e045872e85ef0bdc5fb45a18b421ef2375c0b5015e1baa6d0c51f23e935f608385209aef50245a446078036181a477caef11dd31a65a38aef16f92ca654783191651037e0b080de870b0fdc6d040df81be0e12569cad318d129be94e8a6f195135ae4fa8aef13fd0d668288358978f07dc5e34d5183d2237c0e44d4b811a07ea6a4c37d136226b24b9c9730dda1aa4636496f825e06e40118030887f0d6421f896e935f006c4d787212461276e108820713b5351686f85a4916f22dca1c4bd58cda19e42b34bcf874e4b5a55ccfe31c5a0fe47ef4a618dca4e8a529d2a70471289e5ea893f094e2ae249fc93f144e29841888a5295732ae45e74d4388ca14d26a0c6f90be934f623283b49a77042c14a4d3589fe1c0a698c413017934a65588d189a4b0dfc0314d1f9b6e3b647f1906f1e1d34669a9942f04d9345699893429a23185c8c74bf78dae159a531ca6317ed342e04489329a134aa42374551849a1542333c1f104d9) (ReplayFast.packedGroup 6 0x87417389c5066609aa477cb73174e2d72103caab040e2aa202ec5b500b902b6445801b01aa02b423292a30e0604e413f82ed05ce09c447748fb815a332a453cf611b8a3fdc7fc8e3d1dca18d401a88a691df318c47748c197fe3aaa445c8c1043a006c0258915010e05f40a9916721a2222c05682e105ce23ec6a3830504d523ee72989ca88f32c1c23c8aef162523be58a8a8716122c1c5798b170c06167c102836c91db17d44a493531d6d23a62bf93529183459ca554817847a523466e45658d563b6226bc6ab0cb90dbe77486ab1de50d9e23c8ac685bb2d645b08b4916be22245ab40ad85da02b214fd2471d810486650829f1d5902b617082dd024211a42c0821d0d0215948b380ac85bb0484231846905ba462c059926e85bb0d9c10e91a50cda19f4339812108c61174234816705ba0b548b3926713960dbc26b8e951fe63b947fa8ccd15050dbe8b3821d24ce0dbc26bc8c1015b03bc10e926f009602b448a436f84fe366c58b8bc3155a2ec42cf8e5a86cf118c22e846921a2205a16ec21d234a19b433e86730242118c22e846905ba0d9c17382dd043a059c8b390d102fa222c0a9829511da0dbc26b8ccd1d2a3b947fb8cfb0aea4a1226bc21d24ce459c46088e886df08748b390d11116499c26b80a106de245405690b504e223ba476d2a301dd23a6474891489af087493389131b350b762c0821d20622eda090c46308d24344aa9846327e223b409084d705ba305226bc2e708c604849f884d691db0484234821d21a205f40a9815508c619f48d288ed22a2006c62648ed85ce135e4708b12840f26cc26b8bbe824311a486884632aa611a4868916706c6118c22e821d0242131400d8915011203ba090c8ed11f60484234835f08c60bb410e926712b20b7456d8525034a258c13f8525034a081c5f9831f1891081e103835304fe432442c881f0bea48f474f81af0801256658b82e718c523b623490d108c6554c090867d0ce62c5c231846921a2117440b821d02fa0d8c1af82e711da22cc5a248ed8a4a301c476831b15cd23ee090852508d20d7c231858111f60b8410e90d102fa054c0aa895914b6454462685651311296e86881a5211a2626176868092b3459c10e90d1111605f40a98c4305da333458b48fb824211a48b3821d21a2222c0be8153188619cc33e8d9b162d048617082e712b20d7c23490d108c61a942c08681211a08741b18565122a296c22e83950242126493388fb161d048617382e10d4a459c10e90d1111605f40a98c430caa1a04846812092b31a94292846922ce0874868888b02fa054c621926706c60d7c1ca846308ba195433e881705ce0484aa9847911f7126447d84990d4a2564292896391662afa4acc31b167923ee47d8c0b15a923ee26e84cf15c10486292821d21a205f4933816701c6366c0908aab11da454447d82131efe258a090ce951b8a3b9467d8121000123b60aa815312b2454452d88fb11da133c4c449598a4a256426e8ac094b702ac8a847f39072453c9fb441d8fe61072504c7f314b6082450447b7a6f21edc81a4bc189ea073a52dc7f3083a296a58fc2091be12c3659790ed11664fca578ce33035e3a42576cea107ee3792575ce6507ee376249ccfeb1fd23d5449c8f2e889f009c22789d895cb2d845ae8a3327be2c7a56cc0bd0386257a53fc5e70bc229fc4b249fd9296405470749fb9982132a4fccdeb1bf127ce6f78e35055e377a20ec2110839045600d8031022a02da49ec331183d132e265893c93db27cc4f689fb13fa27fcad089f8904b2c345858af31622209458246d18c9a1b42563cb0722062c4a561c50908e92afe5638ac309322afa50fc18f0395034606480d113f5285e23884f319e6330422a4a0f980a287a26ac4d51789283628a85190a36309a4f5caeb15e230924f4c4df09ba283a4f3c9e913ce136c4f549b395562ab24b0d00d1a79170e46e89b289ab258449a84cf178106962e181a515b22bb426a8ae492ef25dc50a8c47141925de50b8976988f135450c4af195d62bc426e8c46942f136c2678a1692af09b44ab87c4811b02346454c1faa9e0bba560cac3099e2b0250ece390129045646e811492cb0cd450e48bb917622f23c4c3ed0f110a1e37282868b87259460f437d8d3a0df2134c5c304d12576119895c933f08c44cf42d186920b42408c345102128763a68a1c8a8f085c2a342878ae20a1a356c3350d59243e044890e80bb0a7402e4ab7956e2992510c01b144129d61f98a749d8b17f42ff87b49d832df45b984d915312b8e67f81da889b11345714a73a32e066a1e9ca7307a53afe58b8b13094e28aa539c37b14e53af61a794368fa70a343e94eab95f22bbc57e4e7591ba0732727cb19150e137c5894d4b9a220a0266bc01719ad34f604a8d3b827a04bc0184d298f3650e2658ce4f1961304e0e5818f032a11525f0c5bf22112e662f2942891c32a6418d8b408f33086c470419b83360b842fa94d9173202f43cc819b053617d400d8be106820ed42bf804d08be17cc9a985bd056203347558efc97c334f43cc4845951a2a6454d884513c52e9e26b8a98974b16fca14825297331e6409f819a940f28bc5778a3a93b72c6c5778b208f3317d43cc92e300360ed42bf8e748f330ed42bf85f30b7a4d4ca17819b059a17d44a489db05b60a0412d826d03e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0465b418f8a1a554a058c01b01d602ac05880b3042e09fc0af895b12f60be40c7870306822524a2c419d80e6018413d8271033a0b5c10b80eb035a0d9e72a87c903261b4c593830a835b06b44c68193251506b67be8b34834354ec1b4419d803603ac05980ab0162085c05682ef02be256c4bd82f9032a067481a846e833b351c22982c90e3244cc26a836680e701840ce807304f60b5c3a5827101d603b40d0944b035a37d457341ad88fe11c20d0c0ed01d61d2c13f832703421f2426589492861068619381ad010a068436790fd08e348ac4c041a183421b342798cb2835b03b40758b2715cd01ce0ce806104f609c40768073035a02b417782c50a3e02fc02585d906f7387c1da8b08835b02b41778ae7131a11fc91581ef2ace1bf20cec27b00c22b6a06ec8371fbd018613f82cd0572018406e8217018202cc286957523fe1c0c4a4829881bb018415c82db05c60b3406e8271035a11c41da91970afe02b48f2915d0a4e08cc13f92e30be64d4c47685bd0dae0064010811301ae067423784cd06f511c62388ac30bda17948ae85270806103406b84f708de0d0405691e528021734996828325521944089845528461b3c24986a906d61cd429d867f06761fdc3fd87eb105202b413f8cb114aa2a8c51144718b9a4574293827f099211d46528e1f04fe11c4324951f0c0913262bf8369003223b20d6c23323ca4cb416d82e3059a02b447183b5035a1c0c77e858308ae43c4ab68bf6835b479429d40dd80c20374039c07312010376030852705720b6c166827f035a1734193894901ba0a64138922b06164db49b588f10096035c70f83b50c0906b605682db00c2479429382b904660b8c1668703099a514c19380dd035a0ed489b89830096035c05f808706164aa4673827106f714ec5958909165d06b60308703015a479429382e301da223414d80e3035a387c68f41ad81c606b45e9436f9c3e3022111c0ad0445018616682e305b60184a9380ad232e088e446853a80e7104ca204061857208cc16d82e3059a0a6c13f827104461d740398217018203ac0858c4d00c20ecc011837b03262ad2030c06106dd030610b895080c3085c11980ad01d640c4085854f189a0a6417c816100c2299452f407384460b3417182db057209c449f83b5076609fc3ae85f504660a6c0568583169a4cb48ae8073099a144422b8e6b01821c8439485970992024c17b8b0c81832f5c77e4073876609fc3ae846f25521944324807320f603048a44073872a09fc3ae85f5015a038c0d2807319322f0c7f44b4d86c602b40769453064e44dc4e28bc909120df473c846e927f088c471c2e3113302b44468bac8b2b02b44468a5e8447455c16682e305b60ae48a387192a4a088c119829b015a238c9968b4d072a0ed41b1845711321244145859521da24fc2508b70969b54942758bdb01a652c41ee932d228e1c6413f85f51812387c22b84911699238ea9291470e2e02b44718395076a0d8c4c180bf010e0c2c2ca90ed127e3884754459584fe17d42ca48e3a28e1c6ca92822311c606b41b7ce1f06dd06b689b90311306035c0d64bad85b60b8c5db4951a2ba071a471d453044602b46048d3f00962714471895094d7360c0b68e568b2b038c68f40c18b2a03024b4d26112d23e321b7c82f015a09fc07185f50e4a2f145d691d71dd23614777836f14d52f4e7d58d1e97872f0c1f88def1ab641bc6fd4a5f84fe17d40718fab0e4a297a5a6c0ad04fe0b745a6953c979301840b24bc59e063b0ca498da297873c24768906f1b592efe6a68d78948f08341098a46976f0b3429d4bada3ae39625d3cb13160e2c2c4a38b1893b70b1404781fa8a7702b413f89db174a2fb450387e90a76082c5a0453b974a2fb43f4853b16821fdc5f14ba5986a2d125b9c69718f92d5ea168b4295172c1c5898eb915dd2a0e26e88ee84d72a2c541826a965b00dc5f74b29a55e2d1a56fcd571ea23662324c4870b2e19243514ab3a772169a0ddcadf0375164e8e4956b0b252a9e2ba9153279d0d3672a93bf0c9e15741a64605951e2d4459b86051695225e229925707250876553821d06362aca35ad49f1d75130687b86b4812302442608896954b2a945d64b279a0226342ae87c895cf2b6c6a390fd04d526c600d89b0898313041f0431196762a4c1888b2c95c3006c39c8cb295772de42cf8b7a911732c42ec8a86811f023c17f935b13c102b644580ac843b2f2455d40ad815a0ed410e4adb98c630da10ec0ad1c3e0b9c10e8139187d1f66547831b166d087610e90d1015a0b8417387d915ab387c5604acb8ce62402560d47321c6302255fcba519352ab65948b5495572bbc5464aa9990a3ad217dc0f705f52a0e59383151519296e25a8980942f007c56542d985b20aac6fb49b39ffa1c643909391238526261368d1128cd0546489815092b325647098e4907e639124acc9591f420fd4800495987f20fdc7ce48ff8cfa0ae450b84748fb305f40ab87d9139523060f981f1118123ee390871719c123060858c4282a330fc4ed8eab11822bbc59d8151167902b6056888b826a087447f817c89af15ac26b40d581aa3bbc2b88ef081ab15bc2b585691de502b6445813702f20874056835f003623ec98189c501a923ee00d888b015a0d7c09c813702f2035447d895892c744dca298bd292b3) (ReplayFast.packedGroup 6 0x10b4a0593d506d6126450d920515291ab62fd839b0b9a17ac3128a9a8c0b278c5498a8f094a01a463887410c0a2a7233fc5fb0e5216ac7fe8a9e8cc709fc54d820d0bf6198c33f8a9d094a2a3ca028673153e465c2d58a908cff09ec55546638ffe09ec5464621841a1d142fd890712064c44310885710ba218c8518821203622143138569029e2a1430b8a9318e2483c65e91db00ce0fc403d93390f06029a0a7c569041a145419780c9113e432cacd80e700ae16342da803500f201a42d3886f20461d7c0c49217029e1ea2328ca850c2e2a4a302c2e91555171e3ff827d1519165638d872927c9164e1af8a908b1f53a488e456185ce0b3c16d8a1b15124f7c543453b84de2a12293c6dd043e318a27bc5bd2ae1135636f8528899302b48a38efc898b129452044b58b1a1e2223fc041185246a223dc5791cdd11c60568a8a87c70f8c803443187e6563220dc71b185d0f8e1f194131f310f8e1fa83f31c810ebe218843703ee2eea1cfc1ff058e198a1b3c03925850d5e28e89ad08a90d464468bfa869b2f4415c4311951a0d444f142f78572120414c82f721ae4b9a16cc069140d09663a087e884a34d0c6cf422385a62c92077c0ef073a0ea46d541bb86c6013a077cfbd073e3752014c0610036232401482e300c206740774165815a341a077c27b15b5018601482d705c609ec030827f01de17340dd915d04e2478c4a492e3277e06f487183b51c3e05920ddc061005203bc13f81bb038a17d410ec4b5196505965578164837b11942bf8ae082cb02b413f8b8681df00a452d81bd04e203bc01482d705c609ec030821d076a327c9b28164843b01840de81b90156085c138802905ae0b8c13d80eb069a125459a40ef837a085c01482d705c609ec030804d24b20874996915d216603bc138847b0b1e006c73a8593099a0c146658ba7104a1d2c87f421d80c200a40de925905c6117c10b82d7038a06e4381827101d60d9c5938c9f207224e466584d4837b00a4171827b00c226cc56d41bb815a0b8c4dd4165834653240dd8093105e02b40718ba7037a0b640b241bda806268449780a4837738640c7c3071669059651984a516b9040e3a0818e805300cc00d88c90051034e5238a4d04162ea2014c27b015a034c0308271020600a42e6803319ae48a48cb915d015a09fca93940115b6435c597821d21da128c55040d380c204fc03082b104e209ec0818029006605948ae829b07ca09fc1af8365157e0c14a39915d060a09fc07180d3225d040e014803300c202b4059841104f609c407581030562059670f919718122e64a39402984f600a2069d0ed0b3e3b7471892a51e6100a6069803300c202b40b291890a1604fc177932d22ba232420f841b0ac200a4119845f07c6480c164416580c200cc069816512022b6a0b2c2cd0262050400d8901119e2f6c0dd40d384f600cc059806107ca02b40758103053624040b280d3232e30220ddcc15015a303c61d84a70a75059601980b300c202b4075810301da549c02486ad06be088a069cac924c20a1c4b440bf95ca2c2a019c03300c202b413f80bf265a457413d827105de05942fa89490376085c859847b0a0e03bc0698e292452471c65c889716b606f41d78d3f296e2d220dec57f259906ee019827f02ca25242fa80bf015a09ec177806104e245749968cd72452435c65c82c90682119470f83b528e50596019806122ba4cb40b2821708f603bc06981a5803634ea0b2c0bf015a00cc13d8061034a059405f827b0e062b6a0d2cd3515b50596266846508b6387c1da8e0718362faa09dc0ad193104b612a82510b8e4eba05fc06100664cb48ae80b1017e006c0988141119e2f6c09d91e3068204c400d8141119e2f6c99682db059a04b4056845f09223bf429d40bf8066018400d81310282233c5ed80bf02771194096c3b5113102fe16d8703017e22bc4e440bf8e0604c400d8141119e2f6c138915d05620a6c22f80bf04b213140d288a7106e0d5a05fd15d060a1c0c16d80ad144e2eb2058c217039a04b409d81ba806700cc00d8061009202b44dd88eb015602b413d80b112b500ce030813f00c201240198165056223ac13f85f521c6149c2e682db003602b405f94012a1206f413883b508ca117c4b18471165643b48978311165e180425394a911ed11c6056940104fe44bc1889587165d06f6a29827f25c64a8c1c78d3f1581059613f95188067018409f806111d60ac4138898d037a006c0248033076a119422f89630e0611c2019c061059a02b407680eb006623ac4ad945302ca0ac41388495037a0b6c23f870308ca131e70f947288ff23ac158849505361654244847f1c3e2ab223fc8eb131a006c024846512c611c60d28938837b018416d82b1027e23aca928465076a2b520d6cde3194d063e3a28b7e8163057c17740738e224ed2030c0ad00c202c40c7917d00e6465c0ce85d912a5067600d8c7d193e24ec4c040738162063c039827104f601842ec80c1015a45f4a00827f12021734116418f816209ec030819d0bb24794056818e833b01cc058827104f601848f280c122ba4cb40d684cd033906b605681ad0bb2081c56341ad86821b34263844b19661edc9c1419d8bb22b1a0c7cb9b16e631fa058c06100e609ec0608ada80e70184056827f00e602cc0ce827b01620bbc0c781bd0e06)) (q (ReplayFast.packedGroup 6 0x418c9028a9306d632f441587fd05fa0bac0be42fd804a286c0b48a8f23ce434a175c21f0d222a3213bc0250ebd05a60128a1b02d209d61768a9c82d3009450d82e1150e05a454d827d04ea14cc63142759532128c0ef41698b3e09d454c84a302d109d639f802514360b8454380ad13c614cc54f82d505ce196c5448a8d0d12535434841df82d2077c54d4169804a286c056861b0a4a21140b482258ac22a720f1c2e7151905a60128a1b015a186c2928845004a0bac50d4025804a2a740b4802505d22a72012c0250dfa2a620b4c16905c62b6a019c0690e76250c019911483bf09f4555418d90ba077489d4169804a2a640b484a709362a743f68a9482d305a40c68a9c82d305a41748a8c831b05a454680250ac22a620b4c02515de2a62093c63501ee049a019c1dd03b2077c0b44025a16e2a340128a950066195407e8a9d0cee19cc56d40fd84161284a3e40c38192180c2d440338066030c4f14033a28e549c9b2871f0065030e0618a85004a2a540a6820901fa540c29b90b729b213ac0f48a8d153e2a5c39e8adb05c62a74250868710d21fdca67883915264fdc1b5908681fb030c5428a9b01fa2a743aa8c9f27fa0ba45488a8d18f617342e98a9f09fe534a07ec0c315362a140128a95120e240c3ae873f0d0e128430180c904120cbc0a6851928da48943fb87fb0fea1e8441c81e310ca05d4925807f096603f417e806500ce0632061c025152a09bc54680c3044a09cc54d946d0fee20e49fb836b07650896a6c8a9d05c609bc56d40c3804a2a54547849f04e2278c1378a8d029a484c3d087f70d2209cc54d4025804a2a7434b87550a5e1ec4927402581862a6c3ac8024818742dc0618a8c804b0094547914713c6082400e814f152642dc546874306761fec41480c3153608941b5917504e62a12112c02507662a3a061c01d004a2a3c0a78a93044a030c548414f86ee50343f084368187082c30080c3029e2a7c8f289e2844b42dc546946d04161cfc0128a8f27fa549c27e940d13c645fc54940c38c022202012c0c304ea278c0128a8d044a0db4301853a84eb12a413f8a9b0b3e180c5428e0904ea2a32061c0c313c609fc54d859f0621030e0348209004a2a340618a8905a6444c54d87a304ee406c3ba8a8481870094546875b044a007419a845305960eec18180c30b520db629b8a9a804b082403484a90e8653848a1401d804a2a3c00e8a9d06da2a6c13f860b0c1a278c5498a8506e6286c0348209209e1e343c587a11072208488993f922ea2a2454a836b22510dce00e8a9d004a2a3c1b984a309190dce1b9848d95320db4a0b8a9a86e70db454d860d150a182c549827f13c6007454e8025151e1d049268c7110b6215c451882122ea09f41d08a8d05aa1cba1b6c01d153a009454785fb0e523084447882906da278c2a58a1b06e622242468cbc8a970db44f1801d153a17ec0128a8f1842223c3c88069041216a482780c90ca10db600e8a9d004a2a3c2cf85fb015a286c188c27b151a082c1b6401d8d5a2a6c00e8a99004a2a3c38d87290a96183c54986bd0caa3ff4188454b8b82184c549854b0d5a2a6c00e8a99004a2a3c38d8729120a1af432a8c5906232a7c2e391330f1e0c422e3c4eb09fa2a5c3618a908b831c6c394890516dd0076292801d0ebd123654a836b24090096482848d153600944cd8a9c804b00942e380ad091a2a6ca0b8a990b822a4a246c0250e36123485e8a98891b186c24680250b8e2a4c05685c193c6032c10886d30b8203920a7c0cb0412053a012c6211536286c00e861715261c6c2fd93fd228e2a444f182090196009454f94bb151a053ea3694a90ff61e4441493cb01c9009650d801d0c2e2a4c38d93fd152218143108a9b0e7e17ec2e98625111e224401287fd152e51b40a746218c0a286c00e861715261c6c13f860d13c62a149fe94d92a0642dc5488a9f09d62a3439b8a97288e21a2302c905153a266c24645c78e5247cc3c1448d953a0bb454d8a9d143600749b289e30c2e2a4c10494050caa1ca438d85fb27fa3ff45488a9f0ba61b0ca548a97029f5214546401d9532171c3c48a9b0cc6278c0a7860f0c262a7438d89050c42007454a414f953a18441068a9b153a181433189e30c422a5433f8a910e522a140a7911f1ffa491c3ed844b0919053e3a285fb120e240c42b885d10c6428c80d88850c4e053c93c46058cc618123c4c5c7153a1ab6482899a8b8f2a6435685c715351ab6253820d0bf63244547866313c64c4442e86ad203617048ed4783952a1084305861715321e0c35687888f071e0c3c4c9e3015a198c50d4783953a2a6c310875f85da286a310c49b0c41185e38d8617228e278a30bc60b0c2e038ca79875c8b2b0ddc2ca475da16e2a32356c6fd06e72a4c30b8a850192182c54d85fb0e52286c9d88a99042232441b98a8f2b3647cc80d8a9510ba1264a05437394362a4c30b8a850192182c54d85fb0e5208446488a8f23e62a5424c940b130e216c42b885d0b3620e4851901b113e039c02b803500de0b543bb8a890ec20dcc8b845c18422025c06586ad094e170450d46fd8ffe158454646ad8ac22aaa2e0c7410e461c6c2fd8729120a126454a90d3240a1adc225836b152e10b48618821099e491c4438a9106be44fc35685c117e11b4e06585fb0e521e2c80d882110ba) (ReplayFast.packedGroup 6 0x16642fd43278bce178400d869b18210b260ef83b484eb21d443684d683bf18ac0ef85e10bd6179c00d832718b21194a81845f08d20d8c1ca81090e9a09f413983b304ea0ccc21e925d1a921a6c32582ef244e059c33f8feb1b723c4476d8fe70ad60dca13ac5e10bce006c62c95030e9a094c13a95650bf6155c557847884eb179c2f0874d0bd6006c13a82ef1afa259434d89c105920de436694c3178d077e19384652a06178400d85e718b217ac22f84690e9a0a6c17082b10ca617ec0ef86ff132226ac1bc86cd0d9e530c13982531dfa0332193c357064e0b342f0801b0bce316433e862b0766192421e92a905710d5e19394d9059a178400d85e718b219f4170874d08de1bc431581c107660ae432586311dfa3482193c5e10036179c62c832702121d34139862b04fa0ecc4d5897306ae0bbc25d8379215a31b428e83bb08de143457344bb8c561d344b983570976165c245864b15d241dc57344bb8bce1d342f5898f08ab073c44543578bce17843a685eb0036259434d89c1131e1b340ad846e864f179c2f0801b18b207ce19a893c821317ac13f80bd0a1a04240f981eb0d5a072a186c39307650426315827f0bd602f42868c930bce17843a6801b18b21154951810908ea12ec2368cef0cfa0d5c341830c8213115495185e104fe006c2f38c590bd602f413e850d117a1d340248d3b027e04d42fd95110aae4d9c19382ef19de042222ac3b504fe17ac05e850d009611544af86af0ac2194609a86508d5f143400d88c506fa117cabc45618bd609fc025845512be1c5404380bd238e178400d85e718b2141c286874d0d3217ecabc8cef0aae158465c8ccb0305115613f85eb017a15649b385e10036179c62c850d19261d340f381bf042a17ec2ab90f108aa11bc677867d061919fe00e88ef1506426a0e4c1f103d207222fdc01b17aa17ac2fd405f9a22017c4c4432780fa06fc09f851f02c60bba152c8011016200c811877f123101f6656867f1a6e0c9c03e8ce3054a0c9c67a8add23ad0c9e35983950d5e0cd4198835f0d8602f407180ad05de0a6c19346c383f20cd4198813f20ee0bba359c71f03d6350c95186af0cfe34840fc87270e3e1cb422f846509221bec53282e11c391abe33f8bca8d5b09fc331827f0cfe07e4393871f066a1cb419886ad0d7a1abc17786ff0d6641dca8246b386660cc41da8add17691abe13f829b0ac233d456e8bbc8d5b071469846918ae6247233fc46915ba11a44be466395ae4be2328c21521a2072a314c24b0501189e0718327998e32b46968acf18b9018603081df005107060e081f913590186286850900c200a40f982cd04fe42841da83270afe119447682b880c31424014833100c118964fc8df28c4332c400e4617854a2eca2c9c5bd0b25184e01f8cc883072c5c5898183161d152e2a595248c1f243486b460d8e320b1c265460b8a3e021c1628e188c0b1d1c194868924ea1a422dbcc090afe387a201c5bd080641e41b485f7002e16dc23745fb8be61bfc2fb45f38b76264a2f7d4191225172e00680652505171e0d7801c8b830e948eb4005836600122d4c03712d516562be94c1286e268c4e345938afe100c2f9416582ca34a22b0c411256d152e20685f48a771014818452780f240843c2887f2526029c18c953089f716d42d98f2a89671ce42e5449f8e9a18ba246d3d5094e1aca072c0e52b36282223bc709089e2a021e2c57514490f0e3cf90988783304c23643b18e861aba1b9c05706cd0db62ba8a52869f324c14b433b8d9e1c0218dc8d505dd06968e085ee832307340c881a48623006c52e430d84fa0bba181c7290e620d3c5f3841a85d700fc95c92ce85a313ec36687510dfd060e51584a7041a1d0429286a51246247c23b8687029a0bac58a93d5189647847bf933f273e4e6c42b858b0ad618cc1d08059006e03e4410884305fa1ddc3cb889300da4114a4d84df05a24d044088813101e004c418818308920f148ac42d18876145448f8601241e1b141db8b0522e62c441e183c105a10bf607c80370b161d844168ec50f6a4d0422483c114f610aa175c27f13de28ac2c7827d160d030e58b8a2b162a2c2457980c313dd09de94a82b880c302b40308275866a2f2c1774225863600720f1c305061a23c20efc71f0e4e1bfa0d6c0df1a7505a64a98cd8829f073c0d6801c826f074492e9210825716540a741118c1a50da012d031231500760128a1b05ce009450d801d153214cc1708ada803b009450d801d152a09d424c81de803b009450d801d05c22a1a00ec02514360564095817d2a9e044454d8169151e009450d815921e200744828527153e1d34462862e825704ac5468025143604e45438169151e044454d815921e21adc09b8c6d180104de1da845f159a434a095c0251436044454d9417153209dc112411184ee2a740b48a8f004a286c35b80ad13c60bac390872d0d420bf4933901502222a4c095836b197a20ac3fe869103c504ae0b48a8f04ee2a7417e80251436499cabf845f075904460128a1b026e04ac0ac801d120a0ddc49b83d3123610e4abf903726960c1c08842fd8e7e009450d8159015a278c0f4821f04422a3454c88b30d221fec3fc879110520bf43148a9285fb22140128a1b015a278c65e91db29ba0dac1fc859307610bae0b48a8f004a286c0ac80ad13c6))) (q (q (ReplayFast.packedGroup 6 0x193603e864c8c6301f4318452180fa148228fc07d0a3d0eee03e83ba86e301f41b8428980fa0a220ffc07d03fd07ee03e81fa8f070ea47d64775a436112ca5a475d947e167c51e472f84124642396c10f21f91c7e10591cc8cc7007461c8b288c4f0aac56440739922167c03940bf85b60ba417382cf297602fa2d3c697243512362cf848c8b2b29a4531453580fa165225dc8dd255510f620884ba8863056c05e43e98d6a0aa41f48f8d1ef239dc1f684671f110fa621884671d060fa4748443188623f141f38fe8866b1014a8743338d563a4a0fcc43d14dd00a603e802883d7013499541d584121e94909407d83aa1cbc03e846903f21c7c0f5872d08c6117429a84911a4205f453282e30ce63872198c039075233220eacd371a5a31740ea8cac83e747ac60641d58072331c02b858d03aa0cd41988d2117960ea435585130b4e0a6c43b82ef0efa41aa0eac56f1a9d04260ea8c5680fb32b41ca807d02120a6c3138662821301f41998331166a0cd433180ad06620bbc3968ffc80fb1d7403e872f0822042497c85f500c219cc33e81f282131d743978559082201f4663822b06660cd430d827f021225c4a828c93260e01d40d182991c3a0a6c3ba8c9d1a2e33b402180f7068e3e9402b8c668eeb1d7403e8395198e15bca9988790f86313c11d475d8eba31da3b0c57524c51d76850875d25f11d7e01282c88ebb186c1ca8cc71a5a1634656856f25a64b6212ac25513ca283a398c6891c9906962b981a520ad1cbe6968c5d19ea2f3c656472780ae00ec2b6858d074e2aca08fc0f7023d1c266ac89d88d8b1b146f381b51d3d1bf602b87050d561bf2382c3a911c91bf686e87788de30fc43784529893214a237dc3f120bd1bc62d9807b218e4704a9a46d3874e558a362c1b3035e391a361cdcb0dca3722359cfc71fe20fc471a46af8c6a4132356cd7500391a6e9a5951d1f6919fe37285710b6a54c443d865fa0761f8c31a931c84ef09dc72880371afd194e585832116c5192e056827f169e28c45a88a4f15f518664468697092d183e30182628c1b159c39c864d0e0117ee71885fb07f2118c7f345fb9c620fe47f785fb1d1e11947f345fb9b7617ec1fc8fe708ae3f722fdcfe101f205b49908edc8bd715d495d883480bb15d402e45df9f860fa47c58fe10bbe118c7f78edd0aea119422b8e8f1fba010c2db905a8bbf3f0c1f68fe68b7303e415692cb260105760ae903d052916de3df886d0f82010c1578633088e41822b0c0ad04fe48ea28ed303132d13fe00d860e82c715d40b1444f8032113a099c13317451366394860c898f0794460441d9412149420e44bba702056e13f815a82cb01f40b2447994f238ea21fc29b1bc110de2b4843e866f0cdc662440384661f4a1c8c04912dd0de614d8aae86b315cc1ac4357803639d21a8c55d1d010d362b5865e864f01f46d0430584fe056c1e590fd0be1036e0f4918301b506360c69234811b0f8404683da84ab0804101820513bd094e8c09207043642dc64d8ab10b6d08fe5328a5682b7056c94d802882b709c42df91090afa326c33986f30dda1be49a9917d253602b4118922b157e0954129864705fe0acc00b802723f243645ea823f052a1aa48948b5b02b639aa17bc5ed0e7226b216cc5b90c310b262bf8bf884ef00e40218d6e82df03d4682816e83fb2ec45d78a4905d2126c66c41ef9d160aa476c41e3875236b20eac2d91ad5070685b8280832f142c4bf416387e201ec9e781d50b660fc417584d9154d054600a80250c5618b413e81631c3e054497393070afe267c4d78b3482c7009456d41518a162b6a00ac01505c60b6c170802502a214041b74151899a387c1a840158c5609cc2bf840d06d2006400b801508c6119422b82e3059a0b84012801b25ce100c914862d02a20e3c0fe87cd03e20bda0a8c57f081a0da497380172452118c22b93070032119400d8151131e1a8c24781ef05ed05460f587051399009600d85eb0e9a17842f381090592065c83c8369002e0064139862b04fa48a401284570df21bc427f850d18b207040a882e114ca39aa0a8c5e70bc21d3400d89c109962b9a012c5eb0592179c0cb8369002e09cc914827d0c56006400a81090bc2006c13b81e3004a259453f84bb02c60e32012c5eb0bce0da400b922903c618ac00a85e10e9a006c182838d06ae236417790e702a241e401243058bd6179c83c85e10e9a006c6ac83050d1607ac0fc926717ca0bba182c6ed08a9078e31585eb0bce0da400c874d064e132c1a6830503c647da1a6c62b0bce178400d8c590bd6179c1b480190522005483c82ef069a006c49e9167072210da1a6c6ed039e2b9a193c5eb0bce0da400c85e10e9a006c4b289c10976300c4eb42778bd60b242f3819706d2006483c874d0cfa0b341a6419784fa18ac1398197064e1bc437c82c90bce17843a6801b06f223fc13b89ac86f314341588e1f285251ca193c1970a1a1bc437c82c90bce17843a6801b04e618ac13e89c1098e27eca14419785920424315827d06f211e42f385e10e9a17ac2fd851d28e62a9419986cf14860c9c0cb86a90bbd147669f8597087a09aa23cc5e70bc21d342fd81cf202204bc23c84bb8aae006c34d9257087a0a5a23cc13514420bba1bcc109290e04241648e1f053617ac13f8d77136d0d5e2f385e10e9a) (ReplayFast.packedGroup 6 0x6c41f286f90a0e073c1a88135156e0eaa1a8c13514c902561a880948863073c00d896086a319f4283867300360eb430c83b508d20d8c1a888c30d420dfc25d821905dd0d4632085970afa0eb4283802526a6471c30c83b508d2006c2be85670de60d4409043ad8df2194204ac67d004a13dc320857d004a4d4c37c8095015a04d4173897f10250256012857d0ce64b8c9a991c70e521bcc37c8507012a10c400c8049009614841d6812112a510c6012857d26a619cc28386f925c60254218821904f60b3c3e9957908d20ecc69f8c60886319cc2838b5b05dd0256320801b039e403404a8461027a34ec4a688d50d45038612d80e1118d018603086048827018458f432d80c20cb21fac0612aa10fbe030876e87d701843d443d980c221921e3c66f0cf6234a17bc4b105ed0a9602b858d05490c363ed8d5885a31d044ee84a7041a4e64344814b0e82129c10687a10fd6228c9ee817127f61ac425b89ee843f27fc0568a3a83af190c345416b82d6075c3a986b90c9a15f400d866911621e8a0ebc16b0ea619dc35c864d03ae0ed470f81e184fa53220ebc57d082219cc2fb416b8ea609fc00d816b08224a8c4b8884929ae22f44cd9509061905ae315875304fe05ac0eb841305ae147423a41d799260b8c16b84ca82d7327c13f868b0d261a542f480bd0d2e0ed417182ed24b2387c66581fc80c3348c69781d700c205b462f406183ae018402285190a2a0e8c993816a80c3018467b4125843e499a030c1d700c204941ca83d8824b018409284631a4e160428d92a30a7607846998d0f205e0f1a0ebcc9503ae34bc62f83a3195e15b401d835b10161f0c94641e185a201820d8c57d0de617943548566824b01840d88c9508ce349c1f58353024a31e428b8515036a078427241b19a5e0fbc68e83eb06a631e428b85150ada0fd40928d270362213c96043f588b201821f7cc7907d601042228831100e34bc0b58d2287d70fac6918c5f075234ba1f5c1d719ee0fac69143d987b2317a1f5cc5f192a01841ecc4ad05a3117468e41d780c211a467b416b874605aa05cc0b902f205ec28f406183ae01846998d3905a233dc1ec8d1d2a1620b44498465260232521ecc1d705a2115c67b42d183ae34e40308d33195e0b4468e845b192a1c7462f83a51a450b46023950b055617aa0f0c851100e0f620ebcd2700c234cc69c8c5f1a5e1b8c69186ab0a3214541d484ab108220fc43a8895206501860f082d100c234e463c8d0f19ee15dc0eb41e19a5e0b440308d390ad631e46878c5f03c2349c2328457192a34746578d230b6e54320f0c5170a2a0fbc0f0950685a334e41688cf707cf1d7c2c942d19a5e0b4440388ab18bd0b4628c85151082348c35583a3095507b60b6800483c3206c41888512a16139468e81b108be32520ebc3eb247e541a092cc791a4e0fd467b40818af216da030cd39024a07b40f081d700c2020484782d10a32145467b84ed1a5e32bc0238c5f074e448c5fe844b1a39020609281ed03c2075c1688d0f010233da168c061254502060928cd50102206c4288831103a1f0c69c81ed03c21b74a858d1d05a2349c22d8c95008a215465742d18a2e14541f384e283c317d41f2840b08223354687843119ed075e0f68125012e173428b851505a2078427786dd03ae02f469883e519aa349c6878081109a138a277c5f507ca335468784318102203440083d98af632ba0f0c0970b9a07840eb85f5082233da0f0d50519ed075e389851703ae078438685150a0e4d9c61e908b14290b460f6812525c2423c20585f5017a0b446a541ed84fe006c28d85170a2a18ac31681ed254615642bf804b2a0a25c488c9509141a30ac27a89a907b107b66578cf7024a335469c804703da10c46878081103a1f0c42a443184fe423c20590e1017907b613f851513fe025c13e81e119ee34bc386851508fa0ed462f83a717b9049691582731a72173404b815b086213bc04389710b7e33dc88481ed2a26317c64a8caf1a5e0abc09244ef8e26146c0eb81e10e1a1454509908b186110c6915815b012e1734389851b0a2e075c0f0870d0db210c4205843509de28448458c2c8db309cc91544318862141c2fa44efa9be1b640ad914909de34c2440c27f168521be9d28f3c908b4f1458a455f8dc6157a378cdaf1b8637046b886f11ab920de2ef8fec88fb083ca65417580d2082442d885d0f42406c0ba81dd0e5d0bf6038847c806f08340a686870e7e4fd48f0918510b6215c02c88a310420534343820d23c231bc39f9243273e25b48c286330b3a00dc17e93da905f0a8c83a48178aea454c11c481380360a044639332847708ec40b461585020b4e30a826c840b2d145178b4305a62c6a101c01d040a080c4fa42f7aaae176a03ec07d05ed183603e860c8cc301f4330460b80fa182a045c07d011502c603e80b0875f01f41d7439f80fa0e7a407c07d13b5023e03e808e8ff301f465f46d180fa1b423f4c07d15b11f8e03e8dec8fc301f457141db80fa076a239c07d08e50e4603e83908fa701f44af47c980fa27823dbc07d17e9042e03e810a8f6301f447d45c580fa17123d2c07d19c91e8e03e8c52890301f4240479f80fa270a3cbc07d13891e4603e89a28f1b01f44c7478980fa22ea3c2c07d12b5043603e810c804701f401146a980fa1aa2345c07d0d15)) (q (ReplayFast.packedGroup 6 0xe7e00286e71d650a561488e1505290e3607580831cf50a662ec8ee11ca23b7c5308ed682170ae408582c505310e2e6bc81b31b9d0e261568e58870f010c15492bc870717d4a628c8f1919044655883b3076a044401283b3216e2ac41da81112a06103429b862b0eb21e349aa8597043607944d88662822342dc1c18281070e04448c094a6870f0e0c85b8281070e26743a786f90a5d0e1e1c1801b14e61d545d59515193e1aa42df8eae870709fc8f2854b07690e066a0819a866b012c19a43518aea00fc11e85270f790d3e0f88d5085d715d4175433b845612d2006d2850f8200344aa41ff8de607fa17ec21923fd0b76983921885a7010401d80471aa90b461078209145d085e7f486e51fd502568e180950681064610b91c5003631340c881ce858f009433882b5804a127a14bc49915dd0a3e17e85e10bce18ac46c8630849f42941ef4233898a2df209ec5970712113c018413b85a227c2099c57510c21b8c2d04115940627c416889fe821f05b441740b9809202e445b410d8dc60db2045c9e713d2138450c401f87aa130a00bc017003e009c04584ff2715018e13d80ad056619cc1778063021a03b407582c50c8e1f2417c91e5021650e408782b3076a30fa087c395188249841548470821b02b4159867305de0b1c031864704660434379857d01a61bb436883b31a7e30fa086c67304e2018c0868093073642448f2813a821b0acc086938b0d9e4574185410d856619cc05682ef020e0a3c060826a80c70acc323810d0e961ae40318295021e009c3f0410d856602b432382ef08ba118c23482c500c640f40e98717021a29940f78182821b02b41b1835f1dfa04340a780ed01d6023c3c2410d829e03b4075936d0f91018e16282c7056602b403184690ce61174231903d2266299408681ff0d9e344c3c2814e821b09fc20d83030822053a031c673058a0b1c159827f08ba118c1af8469207a1e9418187010d9e344c3c284c9029d014633c80510c8e08cc458849e80a31434339864700c601440e782b520264eac2308469202e40f40e7813d238e045480681330836470c119810d003e471c140824d0ace44841c08387073622b416e41158c522572086c23306361664127856680c7191c10c954b0566471414b4051821a02d4057828104b60454202843505a609948e186730a0e08cc22e84690e2a55e44ec907704ee018c532838d07163c3c76c8fe300a216142ba8cda80c7068c83b806314ca00c476c8e8b1fc607bc07883c485b3407498842d38502106c3238233238e4eac4bf82d3096504568d58115021a105414080b5015e0f9420d86730a0e191c11982d9162e471c19d826521de25d41a7938d09e2292c52b434f815e08cc1a74115821a105414080b5015e106c323823305b2471c13290ef12ea106c20a82d9238e099419d80af046604541a7d195245a0e0c9bc839108d90b669d58fb512fe09b208ac4150ce6141c8e3938d081213c423083b514ca07ba086c6730a0e04348e3954b2702012c024957912fe18fc8d583b508da387c0b481ef14ca1654225934b07d1043632382b3069d034e06986ed0de6025437c857d03fe1a2c2ad942e81a71bb404a868b0df2034c0e7811508d219cc1d68507021a0a0416d82cf045b387c63041158df2034c67881ce821b1bb4379809503fe006c46840d38dda1bcc04a81ff0d1615f4a1786f9016610440578cff238e043408a83b501a5045632393ab01c225fc1408219059e4fb2086c6ed0de602540ff868b0afa50bc059801b0df2191423086d10c1a0384abc8281043253c460940d38dda1bcc04a81ff0d1615f4a1780b5015e104420583ad00361be433985070dba068c086866f078e0384069410d8ce61bb4379809503fe1a2c2be942f015e02d4208840b075a006c37c85070dba068c70882ef04de034c33688d281a707fc16c86a911ce043204ac025022a1be406981cf08d2025427b8e2303630ed470f8b48822b045437c80d3201a073c01286410e52006c37686730a0e26940d881352026489c11685931f6a0eac69f826d0d8e3182116c6f901a6073c23486f901a6105a08ac6f901a6073c1a886410e52006c3768217039a04542f281b12a3e55bc3a4411581a61be40e780ad201a056c2309011012a00942be86730a0e13dc2348431022a1734247837f1a32387c325411588d213dc08b86f90caa388c5b08b5f16b22d74519873f041a2912069c0d308d20d44230908f012a006c37c86dd034604544d2901302190456069846906a211848478095004a15f437c86dd03464d4c8e393ab021b3f647ef8fbf1f0e139c7a940d3822a09ec08a8729015a15f4012810d26a6471c04a86ed0de6173428382710cfa0e7c09080d304590456012810d0afa4d4c37c957912fe0d4484786410de619cc4099353238e1ca410c851f12e20ed43e6826f05b60b3c08a87e302410456173826f05b6030a086c6f92af225fc1a880250c821ca400d857d0dda1bcc2f289a5036202cc05780b51ab2159c08683c323fe198403181148787006c4d2821504320f0633987e4821b4de40869227043232a430a43518c821ca400d86f926ce405ca2785bd0b2e11840e7840b07850256320801b0afa1bb437c86730a0e02542f281b11ab2111420883ab14ca0d4410a83c0888b1904339801b012a15f42f28d590dda) (ReplayFast.packedGroup 6 0x2d441e3c4a31fbd0e468728bf080fb0b0c00d87190e521a7403e91c2870b0d2c0a28a3d015a280405e822d1c5d0d56a018b508697051451e82c30036158c00e84dd09a62d7c5ba94150fb64f8434e8bd48587051451e8b810586133426f84d1003a0f1c5ba42c3828a28f4459817585ce2d0a0a2c17516f205145bf87ff1686059c1f840a9829602a41a5871f05862cb46064145828a2d440ba8b79114a0c9e1748b42828b1a5c0a286bd0cee2c541da866b0cee1174234815d02410c6e4a38b5e828b1a5c7fe8b8102ea2de40a287170eae412c5a18b7509a222ca0bad157028b05145ab82db003a05145c08321162905160a2817505c62c520bac17529b22de20bacb7f02ea051458a801d02060c6c59193d50597218c3fe911d05962d0a091c4a70fee216c88e8123168607545ba431b894e080447c8b750dbe048a0bac69716fe05d45a194d90ffe2de20bac6a116461a5c3908145162a00740ba94bb16f105d65bf82010206129c48884cd09a90516180827b29b20a6c0b387ed028a1a841aa4145940253645bc83010ea2007418a8b310d9e1fb4081817516a2059c6448b7f023a080400d88f916ea134c091802d02e2051411690f12832142489f860c860308945a1428791662d0a118d1fd0fde14a2116c3e916bd07f676f8def1d4e3b6c77091f10f9e22d20fdc01b0ea21c0c37f86c9068215fc30641e5a47a2d820e5c219032a164401181ca838b227c8f78260837f19cc3a5850f0d7a24ec87a417b815a05ec0bc8326837310ec80b419d9812303c2548c3a83230c041c2415f8d560aac23d40ef9dfa11dc4464095812a3ff2011c22d027e464c00d813500460aec16b80ef07220ecc5ad8fab1b6e3c3c7f08169081212b42348f8681df008c16b81c5027e464c09a81e508a603bc70f84aa81df11a422f8ccb118609a2011c22d026a04fc17780230036057c1c883b301dd057e2448083010e0a04308933281df08b409a813f05de12240119193003607140dc81bf00920e4405d83e50502237c308826d03f60f242fc8231033a02ac95194c901de2b141438fae8157387c23581fd03a2332a011c22d037e07148e2813f003606e409a804924ca064405588cf0f12008c18d815f076600a41388469202619cc24a8e1f176912263a9816b0c0e4d62134c4ad094908b6167827d037e071409f9193003604d41348391015607940578089010e147c34c8489173a08b409f83b5086211a4a5f893919961e52134c3b3045b0ba4167813f232604d41348469045909a613d82e9059e09f40df81c5238a04fc0dc833f04de12cc593898d04d2132a259c1351c32332c06144ad9fca0aac76c44ab9dfa2e2a252ced91b6e3f7c7f28fd900722f621c2cd5f070a373a24fc58d1171127624c924321ee14a21e3c195078d0a86150867e86272bdc580831315f107e63a681f8891f0ee40c3848f2a9a12e43858847104e109a247c7070e1e509caaf447594ea15143b443f1859e0b6c1aa42eb87e20baa0d2c3f7034911462ba905682c30584692403b80761b4a048c5c501210eb63a383ac878719cc1e1405181a60142047c1f1011d10f6025843c87770a6c706416f80ee05ba182c3bb097d01f62f2807c83cb06fc30540b181624d22077c0ef1ce5023e0f2808e846308c43fc41d78c82075a16ec3e91405077e89391da83b3142422841d58d9a13cc48841b78e763e020b8c85b10b21e843d5817103b206da02dc06900b607740ea40bf860a02fc0ef812f0afe17dc2dd935504fa18b431582dd26fa1b5c918936b03ca18e216ec1110b760b7416b82e30f221edc6a38ba685bb0ecc326847505ba11bc24782d50c91123e16e85bb05de39fc6a38307170911d6166864908de0acc1e5937c860b15fc8189079017e2d240a88470817f15fc05f830520f240c42384305860a17d4971857f091e11a405f8474891f02fc2bf92e30bea0c1423a80d3091b0074a828cb088eb2b840cd40bf8afe50bc97185f5060a23a437c84650c6211d41c08697017e12f41d94475a0625364286801d192e176430c82e1161511c60e78620860b478c2bf827b0052018c0698305165511b60439460889f15e42ba8ff0858f006c1634223940a29045aa8b8104462e0a1eec17902f607ea169c2d324be35ec01a8de887b70f6c50b83dc8277113c167844f04f61cec0ba81670276280c174844f8e7605d410684a50a4a11b4a728d6b089e2ce42e98c4504e22be2227c4a5089e14945d294e5064200742388b3f09a211d434782d7163511d60598117286911c60ca84f924c911b618e845a889f1cec252865b091a05d4227445b968609fc4fa444f8a4a04a44408d6a82eb12940ba93e686ab2de45bf8355162911163a1873f168510c62fa80d30a1a025463e819a882f0ea437e440b87521de2204cd1b115507fe37681fe803f04e409a801f031f09f456d401f825e007c17394c8803f53142fa801b27e2387c2bf845f026a17c400f829f1d3504be1da835f076a15fc2fa812f04fa17dc9aa8adb0cc60ac41e5412f827e04bc00d83b50afe17d413e92e70be64d5434584d9031d0fa604e801c87bf1a1436086570e6e0f6499b41a794f24a6439c81a687ab088493343c782b2469a1e2c20d093a1d04296885b10724fdc3d0868722c20e849da43c38e96212a1d6c7430e7a31221d5d2d510c1)))) (q (q (q (ReplayFast.packedGroup 6 0xf747038071191d00b613782e705b60b3c1748059018602c4050802d191e27f2050c0a125460b6c1748cbb016711a40a740b1819a0ba4173888c81430ba470f82e705b60b3c0668c6080b302c401480590166034c8f1405982b600a408482b300b21ec418382e304f602b406680a0821300a43d8827b02b614d40698063060e09aa058c05904f602b4066802922ba02c48f187a501a6018c87186b90143500405040b1805215f4996827b015a02c42f28063003627541e040b1805215f4996915d04f6056c29a85f105660f2c0588662819b033427e9525019a452c27e852f0a621c6c0f4825326650336a6c85f4805b0ba401682e705b60b3c13d827d067a09bc4a484730e5a0de4061402d819a0b9c16d82e90bda140c1f287510a121ccc016855706f2254c52b40cd819a103439985030afe1d4417382db05d200b42ab810908be0de44a982688213033420682db25461152066c02505d20b3c85b857f06d2006483c875105ce0b6c1f394a726a64b8c2658d4712a607ec22b80cc82070cf411340ab83fe18c422a40a1a25e2cbca39807321d9025617682e305ae19cc5b9801b037e141c04a80a1124a040c28680aa82074a8c2bf850d069e346207fc61901af04246db40a18ce6299c63e409580360a3c04a401f8206035c10a862b0142007c34183ae803f007c06b8103023218ac10a92670f3e0ad497340a18c5618b407f80d722ae085417682e105aa007c13e830520ee54a46a38f6f01423eac66c4119803e4342081c0d70203006c46640ff81ae0bb417080d303ae486206bc02505c2063a00fc0d71c3e013423484650afe0da43d7801e81af009409a827d05c22b4a067c67d070500362ba816d001a5232054c02321d50266105883b261d01f65838b17162604a458440598052465c1da827f0b260ecc02c86f903a60c0c06b827b04fe1e9424586f906061bb43c8806301a602b433e846908ba0bbc81e889728a6053c09088c280b309fc8cb85f4805b006c70d4013802653640548b81063e42dc5a14013824a28f4054813916be01f45b6894512822de426e8287005a2e04009817516fd004e100849b18e6216c3d0916110b2207c42b8843114620e44dc811902361cec26e86870eca195c32c924b27ee536c02c83a10b16033c22488351062004c403854901320d6c1df83fc819f456c43383bd102100b60678b1516f202a409c8b5f09ba0a1c03e8b6d024a28f424d8201029a25144a086dd03aa2dd40c3813b16fe040c343849d0a5200b40918a7710ae046c08c87a1107215ac41093c927ee03fc33280590742040444983b92a9a29ec142413b819e2c545bc80a902722d7c26e82df050d033e5bc80a902722d7c26e807d16da049451e849b029a047488b40a981522dfc19380a916fe007409d80cf170104ee00e8125147a01f45b68507028a2de2067c0cf24b22de2067c139063502a600e80a922ae2de2054c0a91646033c1678b42819f04940678b8102722d7c51e807d16da447445987f7099e20e45ba81b9249502a603e8b6d024a28f4250813b1686163c985911d0fee1e843f588a3015104ee09280cf17021d0451e820d02722d7c03e8b6d029a242c5ba84cf005a127411881170caa0a0c15382b91629033e3a08125147a083403e8b6d094204e45af814d019e136c42d88a31b522c5409d8b23046200b425b849c827701f45b68125147a12843a0813916be033c42d88a31b520b2c58a4139845a2d0c16d81f3170204e45bc81590e8201f45b68125147a2c5432d813b09062d441b5916883e708b45a181f316ea14240ac8125147a04e45bc807d16da006c14b83c516a10a5e1af87410d4a126c3f9885b11e6007414b80d304f629ca14bc219238a0d7c8ec86bf245e106c20a80af07a624ca116c13916f205640928a3d00fa2db4985911d16a21fdc1af87f283e704e45bc81590e8201f45b68125147a242c0ea801d162a04744b6415982b22dfa0bac32105be2c520acc2e902722de45a1807d16da049451e814589362bba09cd18102722dfc49390b716ad04e609c914b168504e68c08b810e6e01f45b68125147a128409c8b51029a03f432a81f306be056209cc07d16da049451e81450272140c5a1930b10662dfa0a2c125147a01f45b6892716fe4c2c48b8b428273452c5ab412582722d0c09285331702455c18f801c827342dc092c12516f201f45b682e7168604e458a82e5052e2dfa09cc225061e0c7410a8b31170214348ff412585ce04e409a8301162901f60a28a3d00fa049422f846508d2434c38c90e716f20d041614125828a28f42b18145147a05d400e8145147a04942998b79116601f40a28a3d003613742698b5f16ea0d941869414824b051451e82c307aa2de203ec145147a01f45bc91570a6604945ab4159822e390a092c07d216e2de203ec145147a158c1a58145147a0b0c0568a01003a01f4279850916ea2d7c116818702b21a5c0819449022e04941434159803a051451e80ad14020b0c03e8509045a02f45af84f316ea0d2c108815909260dac2478b6723e60d5203ec34b05860e1403e8391078e17b438143c7828a28f40ac807d09260b0c00d83c92aca0bb45a883c716fd0f262f287028723051451e815909260d2c35b82c3003619e41c881ff07921b2c35f828687930b0c3398b7f0cf2051451e801b2aca) (ReplayFast.packedGroup 6 0x340ca8b8d01159a07e40438f8d1ef216cc01c827f25fa0db41f286e5017a3e3c09682b325bd042600a8f8d1ef216cc75d8e0b2122419a050c25b014103ee1c78d3e8043008400a8f8c8043367475d803901f616d42ba802105360ac415b823d1e823e3c32f87b8804303ec75d8039004215d40848f8f1f164a343dc90231dfe4cec15d90131e821f9c2308f84821303ec0848e0b0046012475d8039004216d442a82ab0f721ef481d865f10fe09247a090c700ea4cac1f280ad22d9042675d8039004215d49b040fb9b3a39dc01085b51d763e2c94687b90f8240ec3be824900160422021c5d707be168a010c0fb0042382c02182b1011d010e73b80431f1e03ec17881111f0a40d416692a882233aec43087bf10da4c02021c0fb05e23aec2ba93ab0c8e3e2c73b804305660a4c77f82bb04721ee4811933b1b3903ee1798f40804304447c78079012e0bc475d857505e63d0415993ab271639dc00c8021055203ec2e383510f322e24071805107ca2e9a089c58d075222e2088c2f11d76044473b81131e820ac490482bb1dfe367497a87b920464cec7c54113a2363aea088c0791d7616d415790c504b621843de887f0f7e1fc415785750dca03ec0d794f729ea0c92084c7051f0d03fe5d28c5700e62d0460e86a7174903c605685611465039e392859f03c903962b7876d0a25037e33e8a73120103666b785c71ab5035e011943881a7099c0ed40d181a23a4c1558d6481a30aa41568d86819f37ec78a8e5f1e1a4bec78b40cd8aba190c323932481873e346de85c11dbd02ee02580ba81571a2405540bf8d022cd4321830881570ec498a930e810b083c10989fe80e333e45a240599d1606cc2318fde809f15d4465402d8036012c25d40259ad20a8c6c7401f8e76136c9104015804a01c409f802d00e2013c1da8015005a18ac316807109020164012804f04e6073c91580ab003e1b6c6758f7c803f0164016862b004a18b4038848101561c8430485bb04e6073c915957922320b8c14d804f076a007c9b580bf173a021415c857d0bee469c1f2823e817f00b4315862d00e21204166805904fe544498d801927dd02ae01680250d1618b488c804f076a007c13e827f01fd01c60278e1f009e00b402c83b503c10096016802500e1021608992a9059a1482038c02d009e0ed413e836e809f00b413e804f00e2016416480ab08ae02148b98662815701640168071025e09fc027848c810b1034088851080e300b4012801f04fe013ca82827d15b60b8c00a819d029e117c2348268809f15fc016862d04fa006c02792a3003e4464038907908ca117c234813f0bc6273c703826880e300b413e81cf099a0544a574059804a00b2027c02d004a00b4164812f00b201c40278e392a45013e1d9805900e200b420692e70afe09fc00d85f326aa02fc316862b0f1a4c1c09782c904e609f430d85cd20fa122c83b84cd072a0d4c1b1846309ea115c50e9231009e0dfc7358b3505c63bf2027d231091641dc20e836b2012068c00d83932ad200c435080f105de0eec02780b104520c4c60b852313da08d406891750f721f04411882b0f0e207c3c983fb22de039a027c1a305360b8c918804f141622cc5c8404f809e189404286ab0af23794a088e36810b37fc2a18e4a80e300b4316857f0c5610343c6827f0e2a012c3f483b32a12122a02cc02d025e0b242bf82730c5618b413e827f0036466c02c809702d61c5421e804b082222f403a80852a124c1c97383b3017e17dc2f989a707260dac36885ad2a52121c350846f0dae0bbc159807112ee148c06580e50f1620848ba8429085a0ee4385847d171d01c67978f551d1a1f5476d4059825e073a027ce3f1be6150c6fe402d818601c401683b500b202ac02784312a0902ae9718469037a066a027c059005a0ed42bf80c326a6529c971894900e2013c23880ab07020ba434b8281102642ac1d940c3a32e00b2038c04f005a0ed42fa8535025e10342088454809f00b41da899d05c600b402c867d14e500b6016807108c611a49518470805b387c038802d00b2013c06780cd0185033e2fa80d30179033603882b700b200b42be867d191e326c60481971025013e02c802d050201c400d80cd056e0acc02780cf0afa1be422c8c9b286e255a066c02d00e2030e29a80d3187d01f6355840a80e3030c01680cd00fa016401680cd0502030c038857f1516332c2ec8107009a119406c84ad1d7a09b4038857f005a016464d85bf019a0a04061801b066e254c703845f0bb1030e06682e105c62234170802d00b2033406b40719c3e01c417182e1005a03344468c5681633b646bf8e511dc23b7420b8ea281433e2c77f93431b39023e011817b02c901c6066802d00e201f617682d500fa332c2ec901502f217bc2564071819a016401680710b9a10740098a8b011e189c930408f96961d9c59b407180e20b5c0668059005a352c140808f253e0b545f082cd101e040c125801b1c3e05a42ec84ad035a2992047c2d505ae0b342298a651c3e252c66c407180b200b41408d4b253e092c21a801b019a01c4047869b07ca387c52b80b105c20b8c15c80a114c902c661f92272991028606f89d2811f01640168d4b253e0a0421a80710496033470f808f0562101a047c1d128360e5a038cbe1005a033414d8ccb011e07442ec84ad202a)) (q (ReplayFast.packedGroup 6 0x4db42ec854f03ce07dc27a810b2a462092027c39506a604a413b80090382186c027807b1f8e3fac6df84fb07da4bf203dc07b1d0a36e203dc2af021a15141d5404f84ee00240e0861b1d263a0c74685b30219012600486270382501c2da80090042011c0e0861b009e2b2201dc07b00760054681951725162b346808257051215742a6827f00921a041ca8d010aaa4a2c04382b3092a402c0f8846d271247a407d40498076340400a8acd0512340ca8b827f010e02a4024807b0b5a024c00481c104ee52343e087bd101221fc03f80bb0042310456483a7212e411a03fc1c1002a046c30d83e50baa01fc0108c41208e2b2203fc015081e048a03dc03b002a021c5668d011a06545c14485ad012609fc05480490012070400a811b04fe186c13b948d0a861ee43e087bb1e12397c6c4882d101221c49e685a50042150405d840f07ca3c440998c551e2e1174786404985364b7c2ec403b8012070400a811b0c3603e496787bd10fe1bec01d8093013a36b201dc0930012186c00a811b038203e496787bd10fe1bec0f18fbe8013002407c8d7f006a070400a861b007654fc1d383590a7e265201dcd7f03ae00ea022c1ad1d4d00ee01080150382046c30d81f310e621fc01d88190dca118c770403b801203e401d8e51035e00546bf80350382046c30d85db02d6115c231829880770054004803b19a211940b5403b802a070408d861b007604a409783950bb621f443881f2807700546bf81c10236186c1d3889d100a21fc82a85db1dc2119c40c400983b600247288049002a52f413f8023011e43ac05e898b056e0c2c5cf9197155900266bf811703c201ec01080450686076c04b80150236186c751822b00ae259c0048dc72a66351401d814b04b6104c43b86b5012603d43b5807f1d4d01ee23185d900f63b620f0c1db03c20084022801502360d6c40188710c3607ca0f0cedb03c2117476d81c104fe0cd476883ed0b66076c00a811b0c363b5c0f488190ba907cea998ea283d321ec43e882d10e225e462a41e183b6070400a811b04fe186c77081e900420cd40f08ed083d33b8408b80450bb211d20f0c6e30b660fb42ea887d10e2159429c41db9afe075e1d48ed88383005476f80151fc607046de83a901f200fc30d827d1e2a150c14d849e838300547f18dbd002a0ea401c856f0c363c542a181c10536023c74841c1875205b46a2409d81f2186c9e787bb10e215d42d2853f20ce1f043be81b90042074c097803f03820aa40eb946b00de02742e541d78c3654cc0eac16d1e1d06fe30d81b90042074c09781bf0381074e07c93cf0f7621c43de887f007e04142fd85da838303e49e787bb10e215d430d8e8f2a66397a0dfc0f9279e1eec43887c10aea06e4010803f0c360aa40df85a52a6614e429f854120ce0fe47888f0f08ae111c78641bf9b763c4c3b081bd82da3f820dcc35301f2387c00a82431fda2f3c6de411b8ade046a021c0430f6906b60498ed0833712a494040f981f237bc1a9940325ad03e671680f91c6a066c3558e308337005471981ad1bbe03e471a8def10c227cc71687bf10da02047158e0b0a7a1b8c22b8e2e81f337bc0d68ddf01f237bc0d682a91bbd03e607c819a835b382c2348e35025e382c00a8e330ae237bc15582370f7e21b4a4d845f1c5503e607c8e0a8337356c0cd816d1c59066e942856f1c6103e607c845d1c55065e0ca85a707ae079c8c1418f9f561e0c6d3839d1b7505ee8eb80208293024c7984147828e05243b54179874e0082027c6e5009d05d61d484571fb216a42318fe482d737bc76f83f91db505a61ca80e317be35fc9d98ea282cb2ee4632415f911a03fa0adcb7d094e2e0a0acc20d15de4fd49068b3a82a33114ac38b8c829b1d1c2228b44828b008400a8118820b15a4082836c825f04bc010801508d2048a09dc6e51fdd04e63728fe4825f1194010412d8b6a3c92094c021024b11a400a846508be048c0928f171e1e3c4c786863309ae226c3e18ea3251a3622092c469002a1194091846908ca117c00a8269024a3b8476e8ed71afe01f43198274824b113c381812525e61efc436812907522d52094cfef1fce54847ee41259b7e36ec6da863302bd048e4a78216823f044c6df411b8ad23b7a08cc4650e0504462da865e821331446de40a182da047a03dcd7f1ca205b400a8edf1dc201ec355839f0141039e7988f350d563cb2051c45d1b69028622b8eda80f7394476b85b91db1008608480151f1a3aec0738e0b05a64f3c3dc87c1101a1e1c0108f79083242442d980a302c601ec17583cd102e038c7c481a3095e1b7428881c11d7600547c680e71c164f3c08887b8804300547c68ebb01ce382c9e787b92046008479180a10125039e073829b1d760aa40478e7681cf00847918ebb1f1636749e987b92046046c2e48ebb002a3e346ce80391ef2039c95e8f8881cf00547c68f790b66046409183e50ba6039c092867d06f5049600a8f8d1ef216cc09181190ba63aec7c58d9d27a61efc436812481cf3aec00a8f8d1f1636749e987bf10da0464084884501ce04967c78f8b0a7a1aac7c340e78cee0ed407341239d7600547c68f8b1b3a4f4c3de887f0072431c7c784671cee3e1c70f800c8237008479180a11a01046608480128223408c0504109802a0084791861b1d76367413980930212) (ReplayFast.packedGroup 6 0xa6c03f857500f600a402382b301c600040078f131d1e015c035400f87520e9c01080591ea63534745400180a609ec021829b00fe15d403d8029008e09dc11e87c10efa1954171801501c600048378f131cbe05b459b800f16a5014e02182db072a021401f80e300860a6c03f8575007208f43e0877d000241bc789842f00a60dac03d8015007600a41718655008e397c0b68075001e0122042c39500860a6c03f857501c600fc783842e808700a40218f131b76015c03d808f1d1e01fc2ba80e3010201ae0de806a81030aa4747404380f6023c021803f1ade0e540278e1e808701ec03f808f04ee15d407180431cbe0204154823d0f821df40ea80008087015c03d808f04ee02b40718081008601b415d877f10f2109413d9286810301ec047807f072a0e9c1d4802108c6160429d8e8b1fbe0e1c7df407f802a36f47f68f1500fe0054040807b0536023c74882a31eb20abc7f88fed1b7a00e4071804301d60aec0768cd2810300547f1801501023a4404284690051021600a80c2810300546de80391fda15bc11e87c10efa038c7f1816d0752000203fc3a91fc501ee07c807b06a601fc06080810b8e3102040c0f900f6005403f80c1003a090c578407f80fe119c014407f80f60d4c00a841f115e06c203dc021005201ec234847080f700a4231802080eb2d1457c8b370c06098c3ee87df1072217c41493f727aa377459e812b168101a613f80130b3a167c034400f84fe004c2cf803f0b36167407182290072308c9a88c871c4a082c3dc87c31e2a003c98986850f664b442d98ef701263c22034c03f01c63c3c6438ed8809309c413f8013015a2bfc51f8ba50c06082ca54952523ca13f40f2403784fe004c07180371b7200547f48fe70ad222cc5a28f111db6167c64340378a4a09fc00980ad01c60124494892d168a28bc253820d00d2326461984dd099e007459f914100e600dc59e4069815a01245178b4527aa215c851820d094e24ac292827f00260f942ad801d09a6137c59f8b4702be09c40ec835f15f2054459d802123661a440ac40498092084c292827f002602b48cb815e809314940568c9909ba00740148525015a2bbc4468efd07660ed41bf84690a8d00fe0248015005235fc6dd856f04e200fc02384631ade36e415481b32822028a027c4631b7216046bf80151b7a14ec1c38dac807f03e46de80e3007e4f3c3e08787268e36b40498d8b00f2027c23481a301b1012601092d71afd010e9a7933a807709fc00940099dbe2af47f8400384e600540018fed1dba15d4695861b04fa010c6dd8f130072015c97a87b90f7a21fc0048fc301263cc42da8451009200ec459892d08b62be40c48211019246748cf801f10ae0694a9783ef025e03cc7474049802a000c7f6827f07f20fcc7188335004100ee01d86dd0087000c00a861b04e63fb476e8dbb00720db42d985b502923f0a01dc27d0006005413f861b04e63fb476e8fe70aea36ec789803925ea1ef443f80091f86024c79885b508a20db41f2803b00864194a808735168227fc57e8a3b04ba01a423e8097037d010e0018fc301263cc413f8043168227fc57e8b6517261cf4434825f1a19010e1f2801500063fb43ac862f28ae550c231813a8077000c13f82ed05aa0b84a0b8b41010a2dec5908ba70cb602aa004c01500063fb430d83b7106e417a001c2730012070430d80030372008401d8129025e0e540e9403b8012000c0e0803b1ade01d4745403b800603e40e0804907f2005408d800903724b3c010803b1b72115c6da84631b6e02046df403b8382000c07c80090372005408d92cf0f7240ec024803b25260cac8f8804f0f7621c43de887f004208a430d807b07523c3c55c858d04be115c02183491fb101ee0048003013a070201dc009000600ec0e08d8b1e5a01d61d4809c809f000c07c81c107f200240dc8015023600ec96787bb10e2008430d853f0b6a17442d28d8b02ea3cba024c009000603e400a811b00764b3c3dd88710f7a21fc0e0861b20ce415c29f8d8b0b4a0ea479640038006008400493230f82202470f9280808f0adc047400384fe0054a5e804b066a011c23180492a06000a024c01b134e457c9c4400386a6011c231827f066a00ec00481c1002a046c30d8003025e09dc11c87bd0f7621fc438804907ca49bc1ca95331e120fb47884049a0be1144792400388c609fc19a80090382186c024845d00050126231827f066a0f9405d8083058e2ddca918b7d24a62da2001c5db11061f0c9a8928d000636b46dc82f71b69011e024803b0012013c02392d70041011e0238277002a00240e0827f0c360cd403d8e671e6a3cbc79285b307da04ca023c0090382005408d827f0c36011c010812f066a01d42d9812c80eb0db42eb8039110636fc3e182ab2a89011e00480470382005430d807500f716d4091836c80eb3cd479783f30dc610da027c049007600240e0827f0c36013c89c83e5081e00848fd8803100a21c443f845101ce14e2027c049007600242ec817b0382002413b85d9291a1eec43887b92076005408d827f0c360cd420780bb017a22f42a192f10b4a14e408280750106070c29f85850b12039c08486e50e6e04e437082472a463a4c7d8816d172e0e3c5688a34809300ec00a94bd04fe0e54024835300960cd4094804f099a103c21987e9017a))) (q (q (ReplayFast.packedGroup 6 0x3060608085802a0ce40738b9b01fa02147278acb0786081a042c0fd099a0ce40738b9b14562c4c5778eb9093606bc58780850f2903f64598b1281cf2c4c4598b1301ce2c4426784d31616040400e40e7899a039c00a87030caa470c1768b171626018c10894151efe2c3a073c7950d06393a06dc2cf160d03061738b06810b1a5c04240b580524d9a048c441102a0f3a03dd18d0e4613e40ca916307a2460c0cc80db00f610e203cc50f00524662020d013280a147201dc653003900de9a180570d3d00a60b580371216086400a80410052106c03c809101fa02d4011803b143e0302048c35f02dd01e600a91c30836242c3a88219121e02440e640378a1a039c01b8395028a01e423481ce80f300540d188af287e008407c8bdf00f211fa0a2c06904b600dc1ca818706a600546408037028a07240724187802a22bc0108bdf03f900de66780371f69039e07e83b480f301e475340099e2a002468a8fec810f012c0738215010d061612d8068828f52743b882408137061430740558e8a557c42e88852036215c8518863030e134c108832f0c060dd4064813b0c1e432cace88f524f2320c02a8079013615a40a381a4825702d4057812a81bf0934635408d97be0082020c50909e60234286846308ce16b437c86dd00d6007407c802115e201041fb81be811b19e437786f50cda02b4354808c8007000c06f40138006004a082c0030209075e00183ac80a7000c02940f1800603c20eac0030eb9039600180e481c7000c9a580e3297203920e9c6330b6612c497f881b10da20c4428865d0886126441e41cb8192082419641c5844a00745a2831506422ccc99e8b828387000c9e180128383086c8ff41bf8ae6414c1ae41bd853a3d6a0dcc7b90a7e53ea0d8c463057106be339821c835b103c03541a782ea2b6a008c1af2a6a004494141898096024a0c0c6ab0c2502163ba844b12621b541be80848057180c064832f04224fd40158c45130e052442b886300ca019c85190cb113e16d403c8147031206043c0414787ea0fbc99d81470f9506060648180830b015c0d24181830a06040e241a5806a01bc293877a83430edcaca4069800601a20cbc98527ea1c44260418f8b3e1cfc254818f112222a4a738c20831f1e4c3d3872f03ba484a0c6c1df197905fe03583e901f105d6339801514b505c60bf852a829b186c0a6416f802a557205cc023017105ae00a94be82b30054aa44037802a00da07dc54d01f5014e102805282ab08040b84127854e049a01ec03d02dd036e0f880da816f108c1ca813520ee54a40aa80b702b105a627d881682b3387c0c7804b03410546867872c82930b64acd413d84360be2015c02b2621046e08d8b6081af332c2ec810701ad04ee19780c907d502665ac8b3901322d8209cc29d1cd104565898cc315e500060008114826700049dd4037800200da00dc01b032d02a600080a8825b006c2e1412b803611da06fc00101bd040e0008102812b000404a40ef803603ba08dc00105b9043600d81d88217000423641058002088a07ec001066903ee00d81a681eb006c09e40b9800202e2028c00100a103ce000820281e3000440940ed8002095206dc01b01b5023600d808c81d7006c38440e780025182072c0012665038e0008d4a81b3000420e408b8002022a061c01b0899030600d83d2817b006c23c40bb80021e6a05bc01b0dd502b600d8bd48157000445e40a3800235aa04fc0010e290276000898a812700049c0408780362452042c01b0ce901fe0008c9280f7006c1b8407580021f1a036c001016d01ae00080bc80d300041404031803600c2031c00113dd016600089dc80a700044fa404f800227da024c16d1aa9011e1598a78808b0e8c5ef40438d56039201fc18d27a900ee20a8d0b083d00de91380510e0500a600a86be801f13d40e54001805200dc0008d7f001e1a9400a80e31dba3a8c08d8ed900ae16341d48ab2806f00046bf8035008d003e0008edd00760054751858d1dbe09c401f827b0236187c30e8029001e2d142cf8b37006e010c59c4037925a02b451780011afe3a8c02b822b0caa005476f8cab0076038c9e080631d5a0afc01b846904ee3944036816d0eee40943da88a10c7a0f6201bc0011afe3a8c02b80e325da0082007c339001e22cc2668036801f00540008edf001e038c02286dd01e2549c10f4045801e02b451d80ad23ca2902007c00f008a000476e8d7f00520124034816d2a4a119c7284049a3ca2e0a022c0011d463b746bf833901c6013c024872702da0112027c01500023b7c01d85d31dba15a47518d7f01c601a42cf816d276601160978e50808705a41af8020801f00a432a803b0e8e0ca4000801504fe3b7c76e946d0c3a1fdc3fa87eb008a013c021800f07ca29f45bd8b2100c603f42298b6a809f000400a8edf04e200fc6bf8ea300ae3b742c6822b0ad200a413f80e30f6a1ddc55d94fd00da011e07c804704ed0116a3687fb10520d141a389d11d920264213859f137e26d41bb8998801f000400a8edf007651b43fb87eb1d461fd476e861d1afe00a43a38329001e3b5c021933b0f96202462d845d0041010e0a5868d07b218f4160403f8b6616d4022400f8c6e18ec1ec400184e2010c03d803b00a609ec01482e3008e000401f8dbb1ade013c2cf8021168a0e8c02440018086) (ReplayFast.packedGroup 6 0xca00ec01905620acc16d8069002a0b3417082e30506007402781bb06be0d84031805329b2010461d866309420a34145840316e203842a8824b018603aa020d4d900320d841af81bb003a0a6c804823b0f7e21b43dc902304b6113c0a790fb08ae13ac9b1805526960104331828d01bd0106804858506fa336c04c8057008223f202ac4030cc5014e00c828305c60b8416682db003a013c1af8001800203e2027c04f006a014ca6c831f020900ce1ca80332a79010637886c3293500ce07c80cf0d66060441b4019813601e400d805504de00cc17680410c8e404c62184c70032009c4e5822100be0e5496b82a900b1017e323937b20ee03cc00981d101fe244cabf80f501f602b456d40418066026c03c801b002a01541378be92412405409a855d0c9e45541ee82ff04da50c456d4033813601e400d805504de0bbc0ba805f202601043aa8033072a4b5c155806e8067005401994c900ca08ca02fc07900aa09bc04d82ef02ea074400d8be90c8e1aec35c937b0922034c1da801b2992017c1cc40b5892e00ca04dc05504de01e416b82d5058a006c00a943f00aa096c05a839525ae0aac1548059011e01bc92f93ab04721ee481180bf018e536404d8c62818f33f477e40bf9e0209447cb40b5806a536470f94c881371404806813c809f004c0a6804f163a2cdc5a98a3105a245949fd407980aa09bc17082cd05c60acc14d817b002a0e5401a94d9020a019656486e500f1015600a943f018a006c00f82830452387c03282ab00aa0744809808f24be08e496b87b91c2e3e4c7d18da51e0a408c664933b06e6321c02b9345039501be7cd8fa31b4a044c78240659c3e031400d801f05060154034833d05d20b9c1548be9098e4a6401581c7076a4b5c5a98b1d003a013c5188ddb0352072a02cce5d1cfa127c6b44055859e01a201ec3e500d500d606c8034800332641f48000806b057c0094029855204e2003c2e7006a019400f800702ea28fa003c05900261b7451d85dd11b6235c0038063002a0e5403784cd0052007402a8a39021a0d7c51a81a1227900a605a806302b2470c32a8f7f005228da01ac065072a007c1738059002628ec5208035007a0072037c6032b2e026c661403589be0c6430180c92b2e23d4661911f0b9e00d442b90a30c1e098402b8e270fae01ba04dc0c90c06447c64188f510ae15a4851809b2195019603289bd000d01963ad914b217a28ca00fc06500d20ba457e801f017e2e52060c01508d2046205fcaff00d2007e00f80c1017d031616d806881834f7c1678af4817f0b9c51440b58422083402c40af9ec23fe47fb82a11e6d028e5928a4116fa09645c1405b976a43545ee40338026028c5038c5718d2016c0198b40810b011c05f407f80fe0b8400d8085012307bc1d48d6f055235fa042ce8f05523b7203fc39502490026004810880f70a8c6ca40799b7a05e47f64073874e0ea4674406780d2096c2c68ca280cb42dc0344063800e28ca01fc2db011d00be1af8128805700ac0c982cf05b609bc19f8495007e01fc2659433005d00fe011850b05f900ae137806b22960b6c167819f05ce006c1748063012e00740158001053e0c840ad803e80c7005436781330d7d00fe009811d0642055488f8b7c80570ce404b8a290056016406480130c060844ace8cc3002a1e2c80d84cd2a96428c42e8a4104c24954122936b147100f601e8a3500c6001c519850b007e025c00a801300b2032c30091db031a0bd40a4878b073a208421583b7082a0d7c5184063800e28cc8a58a3a807b00fc137803c807f001c51980150a1622fc20f8353025250d201ec0071466452c00a82190026016404b80af00f628ec5148a390192330c0a484d1148205d403c888c80530d7c014812b0735001e0038012805728ec85b8a2e800f0164003802a803f0b6c00d4007800e455c51d4007803e001c1378a41128e28ba003c059000e00f400a8211007e28bc45984cf07f228e431180b507860754518403f84de007e02c88d711b600f410887451452180c2d58a4100d2242c51c84cf0ee605c4516400780b208441f288d7007e290460c85d3036e21ac42d8859145220e440f840107fe0edc031839500ca1084821836b06ee28dc00f81650b56077406280c70aee1c442ff85fd090a03a4003809080cb0164108803f148206dc42e88850ba61d14a6e8a3480c70f9401f8c191482174c02c8211036e216440f83ff076e100442b882110d628a400a8a31086a28d484b8cbd074209e201fc03d00b2084401f8095146201cc51f403f807a1d1402c80b5005228e42678cc32b3228a40658435146900f602c802b87ca05fa00dc02b160e42dc00d402b8672006ca6c915715b5006e0428b0704de004c0608a2b00362c4c015806716063afc347814b00c600fc032911f10c6084448f892315e6045401e813a80cf021406d403f80262c4c031801b010a2c1c47a80fc805702141748b068037021458382e701ce02145838b1300c6247c4918013145600fc0ba8b190f2a136c585801b161e126c015403f9456039c0d184cd010a2c1c58980630422004c3a28b171d7e060c9ea885b0fd6228c167818f007e065c5818b0900ce16740a593fb0e624e6c32a8117024e11bca1d844b126900ae01580fd84de2bca073c4cd010a2c1c5898015003a393c26987ad1621)) (q (ReplayFast.packedGroup 6 0x44dc044853b071a55e422e812d23be093a006c575002e0a6c0048f631d2e00947fa4005801a005c14d93d30f7e21b43dc903b001600540048005056e02a4011913700320ea40218f5b1e7e4eb47eb401980523d92002c015002e0a6c9e987c10efa00343ce87b920460b6c01783a9003205b4002822f1e3100be00a801705360034004856f1eca3a640128ff680533ce49d68fce801b0034232800b001a008c01e80170016003415b8023226e02a414d93d30f7621c43de887f0ade0054014802f024631d4797402f8ade00e43748c750ec605a403e8ef48053002405786e918ea1d8c793400d802e0a6c01c800b0096002415c802f07ca49bc049839508ba00a400680091cda399c02e8e88805f002c00b80090572118c14d93d30f821df43ce8029075200bc0b6822f000a3c42017c0090572118c04b83a905364f4c3e088530f72408c2b780091cbe3a34736933b26860cc4a4992630dd20af42098259035613a2014c01700120ae4231856f1d16005c14d80091fbe3d4c012c1b31a99002e00b80150536002400580291b2e374c2ba86f70f7e21b401282b70d5e3752014c0150016005c17082e305b60a6c00495450f7e21b43f880291ac236640178117056e11947f886351b9e1c0c0da894f064a0c8c1a681d705e205cc60b402f8012002c00a80291b3235842b782fb1af100a60058017053655143df886d004a0adc23280118012364c6dc855f1b7d002e00a800b00223fb2013c46308ca0ae2008c01108ca009c008c039002e0a6c00582350f7e21b43e0879d005200441fc8fe68023005c0058039053608d43df886d00220adc0048f571fce157c7f74011801600e400b829b046a15d43e0879d0f7e21b40148787029e3a3c0b6801080530a6c0048e3f1c8a380c2af8e4b056e07b46f2400b804a002c00a801705364f4c3dd8871056e3f8c78a807d1fe1002e00b8025056e002c00a846500720d4c00480f91ea20fe40948feb1e222ae41ca86168017002c232800b004f005c00481b08017009c00b8039002a002400582b71fc60ea47ac8f150c2e3fc2005c01705364f4c3e087870efa1e7401c80090d8a00a4053800b1fc61c1474840299c8238140508de6804f00942328015002e009415b870305364f4c3de887f0f7e1fc42b7803906a60b3407c812302522a9c2ed83950a7e16bc2d88cdf01ba06d4052832500c22c92012c01700120ae400fc46308e1006673281852685005e00d8009002a005c012826f003e006414e808f08d2363c56f8d95008a365a00fc01500360024017801f1552023c14e8f451c063d8c7b583f724e5007e00a801b004e00a4047943f0036007c96b8009053a3be200fc03904721f043c387b92046007c0048bcf06e63324643933b053a38040e5855300ee06a40534029803600245e78028805f11a400d80091941009600d804f004a00bc0478018805f006c004802f011e2aa2017c015287e006c013808f0072006c0048029008e00cc6cd402780120e9c1d4829d1e8500960278017004a119c01380150322387c0464027802e013c0128467005e00544ac8e1f004e49cc010403380d2096c1528067033600da017c04f002a497ca1f82390f822024455804f0041009e00a83e3004e2f7c7cb402797be127c7804025802a006c0048033007e009401382430081009e00d8025005e0e8c013402580120092019c0330036014c92f8015287e002411c87c10efa015402b811311ca39c4576927280ab497c11c87c11012002452c9273251e2baa029c009074a0ea47384033803600249ae80730065013e00b8469003600246cd8c8500320ea424f804780120aa43e840419aa60a8c6ab403f80124122019c01b00124d7424f8e60805f00240bb4027801201ec6b9401980120aa414e8d66802f006c00482ab0379002600b8027007e0064004801b009a1762013c019002e00bc004845d0b02012c00d8469004e0b1416b82d5207a011ca6c805102061e5c1f28ab703dd009e00c802f001211a400b846308ba191c0258bcd004e021c177817502ba01b404f912d016900be00c801700120d4c020802f0171005e01980090032005c026c0150b020ba416780472532118caa54033802e002400d8019059e0b9c2ec804d020e48240a184652361005e0048033003211a400d80810066002400b801908c611a40e78ada802f013c00c803308d2002423181cf002a1174a6c86732386014c16282d51c0e040c0dd801701dd014e0198673009e00640048463002a11a4177816700fe073c356900926a21f043c3856f0036044c1b3800b055237647318e65036a07d2027c0330032118c05940338032005422780090082119402982bb009e00cc6ea90031c963c7480286e900720fe496781b9102d00ce0198fe4809f00240274053803201042328137202a48242ae864f009e3fbc02084651fca014c1af8055266a0f8202ac01500aa044c6ff8f1f1e36058c78540559fe2358c6e881631b65014e0928040809f0aac00d404197d2006a019c11f1e2d00768668fd48013006400e82db00d20ac415982e305c20b340b5915704b60054009803506be326405185d30011007600c801d009601b403a81ad013a020c062826f05620acc16680e50e460c2c684401d80320ac415982e305c20b6c00e81cf1c72005465a850b1782115c01a8c9901c6) (q (ReplayFast.packedGroup 5 0xd5c808818b06fe0f6c7518edf1dba3b8476b8edb06763b42008c29b0e563f4c6a382cf052100261da80090016000414d801108c6035a008c00706c20024025835f0126008c00580012af20e34008800d0cd603c2008c0230536048400680510179003614d80d680130ed4002800700020a6c1a9835f0012117c060846908ca03548068b3524ba038c256812f01f229b47708edb1dae3b7c0e98ed0801300040e784cd0a1a140423180110011002e0038001026a08540be810102a6055c005865112420032008c013217222cc0e1400d853610fc6a381890529002e2118006801300141c48ef2800f000414d8009059e001c047802b01760a440904007801209bc0038001001a0ed417382e9053607ac0268e0f01a2002c0e2400d801209bc00382e900020ed400680c102410036002829b001a11a4232835f14a21e3c01d808b13d60fa4312400d8536351c6cd858100221a041af8463023603343c784a7062d00261da8009000203046314009876a000414d800908ba195400680ed034e089456d82ef29b240f403888e0801b000414d82d505da43440048581010a09ac0a8810b003d002600280b08007536401a400180360b6c002801b001a0ac415b80d500d2096c0008ee71dd236047588eeb1d4a1b9402b81468003006c17082e300d200341588009000202a4011806b00060072004c00929b204fc0ce400180d20084132813f05c60b8400c82cd002e00940018000802f005c0314019a9b2006409f80258cc630ec0a0813104961284018816116e1008603482b7056204fc0a08131003a50c43e2401d8cc6160c3334019a9b2018c2828c0e801b006c006801880230014008401980d2001417182e100320e5412d82771afe3b7401b8ea28033001451881d51db9005e0018c0e802301246eb400d800a29c46bf400b800a29ac0b6833280130b8c44640058012005c002829b1c3e475a004c021000b005c00a829b0012002c0138005001a0adc0548023089e44dc11b87b90f7e40ec4368011001236646d893ad1b19003600b80090572006400e8dd31b9a15d4006401d802e0a6c004856f003a36641c58bbe803b15bc6dc800d802e0a6c37b87bd10fe002437487631ada00946c840058012005c0058027002a0a6c01c8005001a0adc0548023089e08ec89b87b90f7a40ec43f80291e7a21bc00e4029801200a47b3900302223cea014c5df0dd231d43b18f28801b002400b800b004e001400a829b057200640068f6b1ff63a8407b816d0b0d003601c801705360024a4687bd10fe00340148f67021e3a72014c575002e0a6c00486e90ec63a1c0128f4c803316040258009080a) (ReplayFast.packedGroup 3 0x54002800305d2000c003800b0012000414d82cf18c1002e1738002801342dc001c003000b001c000800524c20d4c09480911db9000e00480070006000404a94c6801300240008007000600d428094d916aa149414d831d1742016c01181c080130bb400180b7000e455c10a813524ce244c62b40038006000414d81a680070024003800318c60002004c00500164984004400b80fe002600387d90001001e0038009001e008c005833d076a0d7c055802c8017003c000800b0019003e003800f19e224840e7400f800e0024007833d000200441da800506be0d8c22f84650622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29796 : (runProg 6 (evenMask 217) (s29796,get4 s29796 0) p29796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h84 h86 h88 h92 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7849 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R Z4796 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1950 u40 40),Z5779,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2814 63),Z6961,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5049,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2212,Z6088,Z2212,Z2212⟩,⟨Z3013,(R Z7142 u116 116),Z3013,Z3013⟩⟩,⟨⟨Z429,Z4120,Z429,Z429⟩,⟨Z1491,(R (R Z5326 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u106 Z2387 106),Z6556,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3227 u94 94),(R (R Z7357 u83 83) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4508,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1801,(R (R Z5416 u22 22) u86 86),Z1801,Z1801⟩,⟨(R u113 Z2575 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,Z7746,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4917,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z5814,Z1977,Z1977⟩,⟨(R Z2880 u40 40),Z7010,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z269,Z3858,Z269,Z269⟩,⟨(R u30 Z1295 30),Z5091,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2252,(R (R Z6172 u82 82) u83 83),Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R Z7170 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4258 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u30 Z1519 30),(R (R Z5348 u22 22) u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7416 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,Z4584,Z669,Z669⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨Z2668,(R Z6844 u68 68),Z2668,Z2668⟩,⟨Z3434,(R Z7766 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z4951 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2102,Z5865,Z2102,Z2102⟩,⟨(R u113 Z2940 113),(R Z7029 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3976,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1364 u28 28),Z5143,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2341,(R Z6256 u83 83),Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4301 u22 22) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1659,(R (R Z5369 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6668,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨Z1885,Z5580,Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6872 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3495,(R (R Z7799 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5011,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2172 106),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2988 u42 42),(R (R Z7063 u83 83) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4068,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5178,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2368,Z6420,Z2368,Z2368⟩,⟨(R u30 Z3186 30),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4392,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 Z1752 106),(R (R Z5388 u22 22) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2536 113),(R Z6729 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z7623 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z739 15),Z4747,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1922,Z5715,Z1922,Z1922⟩,⟨Z2781,Z6895,Z2781,Z2781⟩,⟨Z3543,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4855,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,Z5785,Z1959,Z1959⟩,⟨(R u127 Z2837 127),Z6993,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R (R Z5075 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2230,(R Z6104 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4128 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1496 u94 94),(R (R Z5330 u22 22) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 Z2391 106),(R (R Z6576 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3233 63),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4534,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1811,Z5427,Z1811,Z1811⟩,⟨(R u49 Z2596 49),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3380,(R (R Z7750 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4937 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1999 u40 40),Z5826,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7015,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3864,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u30 Z1305 30),Z5106,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2262,(R Z6204 u82 82),Z2262,Z2262⟩,⟨Z3083,(R Z7218 u82 82),Z3083,Z3083⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4269 u22 22) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5353 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,(R (R Z6640 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R Z7465 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u30 Z679 30),Z4604,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1838,Z5538,Z1838,Z1838⟩,⟨(R Z2672 u20 20),(R (R Z6851 u68 68) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3445,Z7775,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),Z4969,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),Z5872,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),(R Z7034 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4012,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u83 83),Z5148,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2345,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4308 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5373 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6684 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z7604,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z719,Z4696,Z719,Z719⟩,⟨Z1893,Z5653,Z1893,Z1893⟩,⟨(R u113 Z2745 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,Z7806,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3771,Z159,Z159⟩,⟨(R u88 Z1165 88),Z5017,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2182 106),(R Z6028 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2992,Z7097,Z2992,Z2992⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4084,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5186,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2374 u42 42),(R Z6432 u108 108),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u30 Z3197 30),(R (R Z7285 u82 82) u108 108),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z569,Z4406,Z569,Z569⟩,⟨Z1761,(R (R Z5396 u22 22) u86 86),Z1761,Z1761⟩,⟨(R u49 Z2542 49),(R Z6738 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z7629,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4764,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,Z5730,Z1930,Z1930⟩,⟨Z2791,(R Z6907 u82 82),Z2791,Z2791⟩,⟨Z3572,(R (R Z7828 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4878,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨(R u127 Z2847 127),Z6997,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1282,(R (R Z5079 u22 22) u86 86),Z1282,Z1282⟩,⟨(R Z2238 u108 108),Z6140,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3042,(R (R Z7156 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1503 30),(R (R Z5335 u22 22) u86 86),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2398,(R (R Z6604 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u63 Z3241 63),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4568,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨(R u49 Z2609 49),(R Z6810 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z7757,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4942 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,⟨(R u92 Z1317 92),Z5124,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2300,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2300,Z2300⟩,⟨(R Z3094 u28 28),(R (R Z7222 u82 82) u108 108),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4276 u22 22) u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5360 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6644 u40 40) u104 104) u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4620,Z689,Z689⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5547,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2705 49),(R Z6861 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3463,(R (R Z7781 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R Z1070 u86 86),Z4991,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2115 106),(R Z5960 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2958 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4044,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1426 92),Z5155,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2351,(R Z6292 u83 83),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4332,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5379 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6712,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4715,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1899,Z5671,Z1899,Z1899⟩,⟨Z2761,(R Z6880 u68 68),Z2761,Z2761⟩,⟨Z3519,(R Z7811 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3794,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5025,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6052,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3002,(R Z7102 u108 108),Z3002,Z3002⟩⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u106 Z2379 106),Z6448,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3211,(R (R Z7291 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z588 u28 28),Z4448,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1783,(R (R Z5407 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2546 49),(R Z6742 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7735,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4786 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,Z5749,Z1934,Z1934⟩,⟨(R Z2801 u86 86),(R Z6911 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3602,(R (R Z7832 u40 40) u104 104),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4900,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1973 u104 104),Z5810,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,Z7001,Z2855,Z2855⟩⟩,⟨⟨Z256,Z3848,Z256,Z256⟩,⟨Z1287,(R (R Z5084 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2248,Z6148,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z7165 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,Z4184,Z460,Z460⟩,⟨(R u30 Z1510 30),(R (R Z5339 u22 22) u86 86),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6628,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7393 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4575,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,Z5522,Z1821,Z1821⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6816 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3413,(R Z7761 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4947 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2029,Z5856,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z7025,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨(R (R Z1339 u82 82) u94 94),Z5136,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2319,(R Z6228 u82 82),Z2319,Z2319⟩,⟨(R u92 Z3101 92),(R Z7249 u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4292 u22 22) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1606,(R (R Z5364 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7481 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4644,Z702,Z702⟩,⟨Z1873,Z5555,Z1873,Z1873⟩,⟨(R u113 Z2727 113),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3488,(R Z7790 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5007,Z1075,Z1075⟩,⟨(R u106 Z2168 106),(R Z5992 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2976,(R Z7051 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4058 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1430 92),Z5161,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2358,Z6348,Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4364,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1735,(R (R Z5384 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6721 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1917,Z5708,Z1917,Z1917⟩,⟨(R Z2776 u22 22),(R Z6885 u83 83),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3525,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3800,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z5032,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2191,(R (R Z6075 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u106 Z3008 106),Z7131,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4108,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1455 30),(R (R Z5316 u22 22) u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2383,(R (R Z6544 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3220,(R Z7322 u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u92 Z594 92),Z4468,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1797,(R (R Z5412 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u49 Z2550 49),(R Z6746 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R (R Z7741 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4790 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,Z5759,Z1944,Z1944⟩,⟨(R Z2805 u86 86),(R Z6916 u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3617,(R Z7845 u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7850 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z4797 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1956,Z5781,Z1956,Z1956⟩,⟨(R u63 Z2815 63),(R Z6968 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5052,Z1235,Z1235⟩,⟨Z2214,(R Z6092 u116 116),Z2214,Z2214⟩,⟨Z3018,(R (R Z7145 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4125 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R (R Z5327 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2388,Z6564,Z2388,Z2388⟩,⟨(R Z3228 u94 94),(R Z7360 u83 83),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4516,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1808,(R (R Z5417 u22 22) u86 86),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z6761 u68 68) u82 82) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3373,Z7747,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3682,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4918,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,Z5815,Z1989,Z1989⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7011 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3860,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1296,Z5094,Z1296,Z1296⟩,⟨Z2259,(R Z6176 u82 82),Z2259,Z2259⟩,⟨Z3068,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4259 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R (R Z5349 u22 22) u86 86),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,Z4588,Z671,Z671⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨(R Z2669 u20 20),(R Z6846 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3436,(R Z7767 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),Z4955,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2104 u42 42),Z5868,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),(R Z7030 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,(R (R Z3986 u22 22) u86 86),Z300,Z300⟩,⟨(R Z1366 u28 28),Z5144,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2342,(R Z6260 u83 83),Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R Z7255 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z506,(R (R Z4302 u22 22) u86 86),Z506,Z506⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5370 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),Z6669,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3271 63),(R Z7592 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,Z4686,Z712,Z712⟩,⟨Z1886,Z5581,Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6873 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3496,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3764,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1154 u24 24),Z5012,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2179 106),(R Z6008 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2989 u42 42),(R Z7064 u83 83),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5179,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2369 u42 42),(R (R Z6422 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3194,(R Z7282 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4398,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u106 Z1753 106),(R (R Z5389 u22 22) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2537 113),(R Z6730 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7624 u108 108) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4752 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5716,Z1923,Z1923⟩,⟨Z2782,(R Z6896 u108 108),Z2782,Z2782⟩,⟨Z3553,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4871,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1960,Z5802,Z1960,Z1960⟩,⟨(R u127 Z2840 127),(R (R Z6994 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1267,(R (R Z5076 u22 22) u86 86),Z1267,Z1267⟩,⟨Z2235,(R Z6108 u83 83),Z2235,Z2235⟩,⟨(R u63 Z3030 63),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1497 u94 94),(R (R Z5331 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z2392 106),(R Z6584 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3234 63),(R Z7376 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4556,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,Z5443,Z1812,Z1812⟩,⟨(R u49 Z2597 49),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4938 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),Z5828,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),(R (R Z7016 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z275,Z3866,Z275,Z275⟩,⟨(R u30 Z1306 30),Z5110,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R Z2263 u42 42),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3085,(R Z7219 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4270 u22 22) u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5354 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),(R (R (R Z6641 u40 40) u104 104) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),Z7467,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u30 Z681 30),Z4608,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5539,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R Z2673 u20 20),(R Z6855 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3452,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,Z4973,Z1063,Z1063⟩,⟨(R u106 Z2110 106),(R Z5890 u83 83),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2953 113),(R Z7035 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4016,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 Z1421 92),Z5151,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2347,(R Z6272 u83 83),Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z7259 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4310 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5374 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6688 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4704,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1894,Z5659,Z1894,Z1894⟩,⟨Z2750,(R (R Z6877 u68 68) u108 108),Z2750,Z2750⟩,⟨Z3505,Z7807,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3773,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1171,Z5019,Z1171,Z1171⟩,⟨(R (R u106 Z2183 106) u108 108),Z6032,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z2994 106),Z7098,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4086,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u92 Z1439 92),Z5188,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u106 Z2375 106),Z6436,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3198,(R (R Z7286 u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z576,Z4408,Z576,Z576⟩,⟨Z1765,(R (R Z5404 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6739 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z7630 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4767,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨Z2793,(R Z6908 u82 82),Z2793,Z2793⟩,⟨Z3575,(R (R Z7829 u40 40) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4879,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1970,Z5807,Z1970,Z1970⟩,⟨(R u127 Z2849 127),(R Z6998 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R (R Z5080 u22 22) u86 86),Z1283,Z1283⟩,⟨(R Z2240 u108 108),(R (R Z6142 u40 40) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1504 30),(R (R Z5336 u22 22) u86 86),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2401,Z6608,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4570,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,Z5484,Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7758,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4943 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,⟨(R u92 Z1318 92),Z5128,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2314,(R Z6212 u82 82),Z2314,Z2314⟩,⟨(R Z3095 u28 28),(R Z7223 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z497,(R (R Z4278 u22 22) u86 86),Z497,Z497⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5361 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),(R (R Z6647 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7472 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4628,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5548,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2706 49),(R Z6862 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,Z7786,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),Z5001,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2116 106),(R (R Z5964 u68 68) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2961,(R Z7047 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1427 92),Z5156,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2352,Z6312,Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z7266 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4336,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1712,(R (R Z5380 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z6713 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1901,Z5703,Z1901,Z1901⟩,⟨Z2767,(R (R Z6881 u68 68) u116 116),Z2767,Z2767⟩,⟨Z3521,Z7813,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3795,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5027,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2187 106),Z6064,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3003 106),(R Z7104 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1452 30),(R (R Z5313 u22 22) u86 86),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u106 Z2380 106),Z6540,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3214,(R Z7292 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z589 u28 28),Z4456,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1788,(R (R Z5408 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3335,(R Z7736 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4787 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,Z5750,Z1941,Z1941⟩,⟨(R Z2802 u86 86),(R (R Z6912 u82 82) u108 108),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3613,(R Z7833 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R (R Z4905 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1974 u104 104),Z5811,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,Z7007,Z2859,Z2859⟩⟩,⟨⟨Z258,Z3849,Z258,Z258⟩,⟨Z1288,(R (R Z5085 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2249,Z6156,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R Z7166 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z470,Z4188,Z470,Z470⟩,⟨(R u30 Z1512 30),(R (R Z5341 u22 22) u86 86),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6630 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7394 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4576,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,Z5523,Z1822,Z1822⟩,⟨Z2652,(R Z6839 u68 68),Z2652,Z2652⟩,⟨Z3417,(R Z7762 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R (R Z4948 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2083,Z5858,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z7026,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3885,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨Z2326,(R Z6232 u82 82),Z2326,Z2326⟩,⟨(R u92 Z3110 92),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z502,(R (R Z4294 u22 22) u86 86),Z502,Z502⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5365 u22 22) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2510 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7483 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1874,Z5558,Z1874,Z1874⟩,⟨(R u113 Z2731 113),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3489,(R Z7794 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1129,Z5008,Z1129,Z1129⟩,⟨(R u106 Z2169 106),(R Z6000 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2978,(R Z7055 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4059 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5163,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2362,Z6410,Z2362,Z2362⟩,⟨Z3175,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4376,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u42 42),(R (R Z5385 u22 22) u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4733,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,Z5712,Z1918,Z1918⟩,⟨(R Z2777 u22 22),Z6891,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3536,(R (R Z7819 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5034,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2193,(R (R Z6076 u40 40) u104 104),Z2193,Z2193⟩,⟨Z3009,(R Z7132 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z421 1),Z4112,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u30 Z1456 30),(R (R Z5317 u22 22) u86 86),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2384,Z6545,Z2384,Z2384⟩,⟨Z3224,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u92 Z603 92),Z4470,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1798,(R (R Z5413 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u49 Z2551 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3353,Z7742,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4791 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1945 u40 40),Z5774,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2806,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2806,Z2806⟩,⟨Z3618,(R (R Z7846 u108 108) u116 116),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7852 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R (R Z4798 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1957,Z5782,Z1957,Z1957⟩,⟨(R u63 Z2826 63),Z6969,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5073 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2215,Z6100,Z2215,Z2215⟩,⟨(R u63 Z3019 63),Z7146,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4126 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u94 94),(R (R Z5328 u22 22) u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2389,Z6566,Z2389,Z2389⟩,⟨(R Z3229 u94 94),(R Z7361 u83 83),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4518,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,Z5420,Z1809,Z1809⟩,⟨Z2594,(R (R Z6762 u68 68) u82 82),Z2594,Z2594⟩,⟨Z3375,(R (R Z7748 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z4919,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1990,Z5816,Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),Z7012,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3861,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1297,Z5100,Z1297,Z1297⟩,⟨Z2260,(R Z6184 u82 82),Z2260,Z2260⟩,⟨Z3071,(R (R (R Z7183 u82 82) u83 83) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4262 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R (R Z5351 u22 22) u86 86),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2454,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z676,Z4592,Z676,Z676⟩,⟨Z1833,Z5534,Z1833,Z1833⟩,⟨(R Z2670 u20 20),(R Z6847 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3437,Z7768,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z4961,Z1023,Z1023⟩,⟨(R Z2105 u42 42),Z5869,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),(R Z7031 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3996,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 Z1370 92),Z5145,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2343,(R Z6264 u83 83),Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z7256 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R Z4303 u22 22) u86 86),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5371 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z6672,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7594 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨Z1891,Z5583,Z1891,Z1891⟩,⟨(R u113 Z2743 113),(R (R Z6874 u68 68) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,(R (R Z7801 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨(R u88 Z1158 88),Z5015,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2180 106),(R (R Z6012 u68 68) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2990 u42 42),(R Z7066 u83 83),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4076,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 Z1436 92),Z5183,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R Z2370 u42 42),(R (R Z6424 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u30 Z3195 30),(R (R Z7283 u82 82) u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z562,Z4400,Z562,Z562⟩,⟨(R u106 Z1755 106),(R (R Z5393 u22 22) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2538 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R Z7625 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),Z4757,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨Z2787,(R Z6898 u116 116),Z2787,Z2787⟩,⟨Z3557,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4872,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1967,Z5803,Z1967,Z1967⟩,⟨(R u127 Z2841 127),Z6995,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1268,(R (R Z5077 u22 22) u86 86),Z1268,Z1268⟩,⟨(R Z2236 u108 108),Z6120,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R (R Z5332 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u106 Z2393 106),Z6600,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z643,Z4560,Z643,Z643⟩,⟨Z1813,Z5456,Z1813,Z1813⟩,⟨(R u49 Z2598 49),(R Z6791 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R (R Z7752 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4940 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),Z5829,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2900 88),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨(R u30 Z1307 30),Z5111,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2264 u42 42),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3088,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z491,(R (R Z4271 u22 22) u86 86),Z491,Z491⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5355 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2479 u40 40),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z684,Z4612,Z684,Z684⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5542,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2700,(R (R (R Z6856 u40 40) u68 68) u104 104),Z2700,Z2700⟩,⟨Z3460,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z4975,Z1064,Z1064⟩,⟨(R u106 Z2112 106),(R Z5956 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2955 113),Z7036,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4028,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5152,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2348,(R (R Z6276 u83 83) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4316,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5376 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6700,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7609 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4712,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1896,Z5660,Z1896,Z1896⟩,⟨Z2753,(R (R Z6878 u68 68) u116 116),Z2753,Z2753⟩,⟨Z3506,(R Z7808 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3774,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1181 u83 83),Z5023,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6036 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u106 Z2997 106),(R (R Z7100 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4088,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5189,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2377,(R Z6438 u116 116),Z2377,Z2377⟩,⟨Z3208,(R Z7289 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z580,Z4420,Z580,Z580⟩,⟨Z1770,(R (R Z5405 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z6740 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z7733,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4784 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,Z5747,Z1932,Z1932⟩,⟨Z2796,(R Z6909 u82 82),Z2796,Z2796⟩,⟨Z3578,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4894,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1971 u104 104),Z5808,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2850 127),Z6999,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨Z1285,(R (R Z5082 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2241,(R (R Z6143 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z7163 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨(R u30 Z1506 30),(R (R Z5337 u22 22) u86 86),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6612 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4572,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z5504,Z1818,Z1818⟩,⟨(R u113 Z2632 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3403,(R Z7759 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4944 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2027 u104 104),Z5853,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1324,Z5134,Z1324,Z1324⟩,⟨Z2317,(R (R Z6216 u82 82) u108 108),Z2317,Z2317⟩,⟨(R Z3096 u28 28),(R (R Z7224 u82 82) u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4282 u22 22) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5362 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6648 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,(R (R Z7473 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u30 Z691 30),Z4635,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5550,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2707 49),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R (R Z7788 u108 108) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),Z5002,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,(R (R Z5968 u68 68) u83 83),Z2135,Z2135⟩,⟨Z2965,(R (R Z7048 u82 82) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4052,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5159,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2356,(R (R Z6323 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R Z7270 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4348,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1733 u42 42),(R (R Z5381 u22 22) u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,Z5704,Z1905,Z1905⟩,⟨Z2774,(R (R Z6882 u68 68) u116 116),Z2774,Z2774⟩,⟨Z3522,(R Z7815 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3797,Z194,Z194⟩,⟨(R u88 Z1216 88),Z5028,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6072,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u106 Z3005 106),Z7128,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4104,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1453 30),(R (R Z5314 u22 22) u86 86),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u106 Z2381 106),(R (R Z6542 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3215,(R Z7299 u83 83),Z3215,Z3215⟩⟩,⟨⟨(R Z590 u28 28),Z4460,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1789,(R (R Z5409 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2548 49),(R Z6744 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3341,Z7739,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4788 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,Z5752,Z1942,Z1942⟩,⟨(R Z2803 u86 86),(R (R Z6914 u82 82) u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3614,(R (R Z7843 u108 108) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z4909,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1975,Z5812,Z1975,Z1975⟩,⟨Z2860,Z7008,Z2860,Z2860⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R u30 Z1293 30),(R (R Z5086 u22 22) u86 86),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2250,(R Z6158 u116 116),Z2250,Z2250⟩,⟨(R u127 Z3061 127),(R Z7167 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R (R Z4254 u22 22) u86 86),Z471,Z471⟩,⟨(R u30 Z1513 30),(R (R Z5342 u22 22) u86 86),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6631 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7396 u83 83) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4580,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,Z5528,Z1826,Z1826⟩,⟨Z2658,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2658,Z2658⟩,⟨Z3418,(R Z7763 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z889 u22 22),(R (R Z4949 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2095,Z5863,Z2095,Z2095⟩,⟨(R u49 Z2930 49),(R Z7027 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3886,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1355,Z5139,Z1355,Z1355⟩,⟨Z2328,(R Z6236 u83 83),Z2328,Z2328⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7251 u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4298 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5367 u22 22) u86 86),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2511 49),(R Z6656 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z7486 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4678,Z706,Z706⟩,⟨Z1879,Z5573,Z1879,Z1879⟩,⟨(R u113 Z2732 113),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3491,(R Z7795 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,Z5009,Z1141,Z1141⟩,⟨(R u106 Z2170 106),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2986 u42 42),(R Z7058 u83 83),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4060 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 Z1432 92),Z5164,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2363,Z6412,Z2363,Z2363⟩,⟨Z3177,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4384,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1737 u42 42),(R (R Z5386 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),(R Z6725 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,(R Z7618 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4735 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1919,Z5713,Z1919,Z1919⟩,⟨(R Z2778 u22 22),Z6892,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3539,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3811,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5043,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨(R u106 Z3010 106),(R Z7134 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1467,(R (R Z5323 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u106 Z2385 106),Z6548,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3225 u94 94),(R (R Z7327 u83 83) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4492,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1799,(R (R Z5414 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2572 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,(R Z7743 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4794 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1946 u40 40),Z5775,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z6927 u83 83) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,(R (R Z7847 u108 108) u116 116),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),Z4822,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1958,Z5784,Z1958,Z1958⟩,⟨(R u127 Z2834 127),Z6992,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,(R (R Z5074 u22 22) u86 86),Z1238,Z1238⟩,⟨Z2229,(R Z6102 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z7149 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4127 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1495 u94 94),(R (R Z5329 u22 22) u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2390,Z6568,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4520,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1810,Z5421,Z1810,Z1810⟩,⟨(R u49 Z2595 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,Z4920,Z810,Z810⟩,⟨(R Z1998 u40 40),Z5824,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7014,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3863,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1298,Z5105,Z1298,Z1298⟩,⟨Z2261,(R Z6196 u82 82),Z2261,Z2261⟩,⟨Z3082,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4266 u22 22) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1553,(R (R Z5352 u22 22) u86 86),Z1553,Z1553⟩,⟨(R Z2476 u40 40),(R (R Z6639 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3256 127),(R Z7463 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z678,Z4600,Z678,Z678⟩,⟨Z1834,Z5536,Z1834,Z1834⟩,⟨(R Z2671 u20 20),(R (R (R Z6849 u40 40) u68 68) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3439,Z7774,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),Z4968,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),Z5871,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),Z7032,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4000,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 Z1371 92),Z5146,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2344,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z7257 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4306 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5372 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2520 49),(R Z6676 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),Z7595,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4692,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1892,Z5604,Z1892,Z1892⟩,⟨(R u113 Z2744 113),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,(R (R Z7802 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3769,Z152,Z152⟩,⟨(R u88 Z1159 88),Z5016,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2181 106),(R (R Z6018 u68 68) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2991 u42 42),(R (R Z7075 u40 40) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4082,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5185,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2373 u42 42),Z6428,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u30 Z3196 30),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨(R u106 Z1756 106),(R (R Z5394 u22 22) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2540 113),(R Z6735 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7627 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),Z4759,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,Z5723,Z1929,Z1929⟩,⟨Z2790,Z6899,Z2790,Z2790⟩,⟨Z3559,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z766 15),Z4875,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1968,Z5805,Z1968,Z1968⟩,⟨(R u127 Z2846 127),(R Z6996 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R (R Z5078 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z6132,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1501 30),(R (R Z5334 u22 22) u86 86),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2394,(R (R Z6603 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4566,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,Z5459,Z1814,Z1814⟩,⟨(R u49 Z2608 49),(R Z6808 u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R (R Z7753 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4941 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z5830,Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7018 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1308,Z5112,Z1308,Z1308⟩,⟨Z2295,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2295,Z2295⟩,⟨(R Z3093 u28 28),(R Z7221 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4274 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5359 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u30 Z688 30),Z4616,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5545,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2701 49),(R Z6857 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,(R (R Z7780 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3745,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1069,Z4980,Z1069,Z1069⟩,⟨(R u106 Z2113 106),(R Z5958 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2956 113),(R Z7044 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4036,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5153,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2350,(R Z6280 u83 83),Z2350,Z2350⟩,⟨(R u127 Z3154 127),(R Z7264 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4320,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5378 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6706 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z7611,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4714,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1897,Z5661,Z1897,Z1897⟩,⟨Z2755,(R Z6879 u68 68),Z2755,Z2755⟩,⟨Z3517,(R Z7810 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5024,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6040 u83 83),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2998,Z7101,Z2998,Z2998⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4092,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u92 Z1443 92),Z5190,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2378,Z6444,Z2378,Z2378⟩,⟨Z3209,(R (R Z7290 u82 82) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z583,Z4436,Z583,Z583⟩,⟨Z1782,(R (R Z5406 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u49 Z2545 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R (R Z7734 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4785 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,Z5748,Z1933,Z1933⟩,⟨Z2800,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2800,Z2800⟩,⟨Z3579,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4897,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1972 u104 104),Z5809,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),Z7000,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨Z1286,(R (R Z5083 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2247,(R (R Z6144 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3050 127),(R (R Z7164 u108 108) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4176,Z459,Z459⟩,⟨(R u30 Z1507 30),(R (R Z5338 u22 22) u86 86),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6618 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4574,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1820,Z5510,Z1820,Z1820⟩,⟨(R u113 Z2634 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R (R Z7760 u108 108) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4946 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2028 u104 104),Z5855,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2926 49),(R Z7024 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3882,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 Z1330 92),Z5135,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2318,(R Z6220 u82 82),Z2318,Z2318⟩,⟨(R Z3097 u28 28),(R Z7248 u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4290 u22 22) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5363 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6650 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7479 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,Z4636,Z693,Z693⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,(R Z7789 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5004,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2167 106),(R Z5980 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2966,(R (R Z7050 u82 82) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4057 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5160,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2357,(R (R Z6324 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4356,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1734 u42 42),(R (R Z5382 u22 22) u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),(R Z6718 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4724,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,Z5707,Z1906,Z1906⟩,⟨(R Z2775 u22 22),(R Z6884 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3524,Z7817,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3799,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1217 88),Z5031,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,(R (R Z6074 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u106 Z3007 106),(R (R Z7130 u40 40) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1454 30),(R (R Z5315 u22 22) u86 86),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2382,(R (R Z6543 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3217,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z591 u28 28),Z4464,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1796,(R (R Z5411 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2549 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z7740,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4789 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨(R Z2804 u86 86),(R Z6915 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3616,(R Z7844 u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),Z4910,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1976 u104 104),Z5813,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2870,(R (R Z7009 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z268 u22 22),Z3855,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u30 Z1294 30),(R (R Z5087 u22 22) u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2251,Z6168,Z2251,Z2251⟩,⟨(R u127 Z3062 127),Z7168,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z480,(R (R Z4257 u22 22) u86 86),Z480,Z480⟩,⟨(R u30 Z1516 30),(R (R Z5343 u22 22) u86 86),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6632 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7397 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4582,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,Z5529,Z1827,Z1827⟩,⟨Z2664,(R (R Z6843 u68 68) u108 108),Z2664,Z2664⟩,⟨Z3420,Z7764,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z939 u20 20),(R (R Z4950 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2096,Z5864,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R (R Z7028 u108 108) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z3911 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨Z2339,(R Z6244 u83 83),Z2339,Z2339⟩,⟨Z3124,(R (R Z7252 u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4300 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R Z5368 u22 22) u86 86),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u49 Z2514 49),Z6660,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z7488,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4679,Z708,Z708⟩,⟨Z1881,Z5577,Z1881,Z1881⟩,⟨(R u113 Z2733 113),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3493,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5010,Z1142,Z1142⟩,⟨(R u106 Z2171 106),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2987,(R (R (R Z7061 u40 40) u83 83) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z344 79),Z4064,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1433 92),Z5170,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2364,Z6416,Z2364,Z2364⟩,⟨(R u30 Z3184 30),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4388,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1749 106),(R (R Z5387 u22 22) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2535 113),(R Z6727 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7622,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z736 15),Z4740,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1920,Z5714,Z1920,Z1920⟩,⟨(R Z2779 u22 22),(R (R Z6894 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3542,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3813,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5045,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2198,(R Z6084 u108 108),Z2198,Z2198⟩,⟨(R u106 Z3011 106),Z7137,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R (R Z5325 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u106 Z2386 106),(R Z6552 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3226 u94 94),(R (R (R Z7355 u40 40) u83 83) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨Z1800,(R (R Z5415 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2573 113),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7744,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4795 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1948 u40 40),Z5777,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2811 63),(R Z6931 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R Z7848 u108 108),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29796 ok29796)
